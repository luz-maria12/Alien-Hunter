/* main.js – versión completa con HUD de vidas/balas, reinicio, audio y drops */

import * as THREE from 'three';
import { GLTFLoader } from 'three/addons/loaders/GLTFLoader.js';
import { FBXLoader } from 'three/addons/loaders/FBXLoader.js';
import { Octree } from 'three/addons/math/Octree.js';
import { Capsule } from 'three/addons/math/Capsule.js';

/* ========================= ESTADO GLOBAL ========================= */
let renderer, scene, camera;
let weaponGroup, leftHand, rightHand;
let clock = new THREE.Clock();
let isReloading = false;
let bullets = [];
let crosshair;
let aliens = [];
let mixers = [];
let lastDamageTime = 0;
let gameOver = false;
let pickups = []; // {mesh, type: 'life'|'ammo', rot, bob, groundY}
let videoScreen, loadingContent;

/* Vidas y balas */
const INITIAL_LIVES = 5;
const INITIAL_AMMO = 100;
let playerLives = INITIAL_LIVES;
let ammoCount = INITIAL_AMMO;

/* ========================= SISTEMA DE NIVELES ========================= */
let currentLevel = 1;
let aliensKilled = 0;
let levelHUD;
const LEVEL_CONFIG = {
  1: { aliensToKill: 10, spawnRate: 3000, maxAliens: 3, environment: 'day' },
  2: { aliensToKill: 15, spawnRate: 2500, maxAliens: 4, environment: 'night' },
  3: { aliensToKill: 20, spawnRate: 2000, maxAliens: 5, environment: 'fog' }
};

/* ========================= LOADING SCREEN ========================= */
let loadingScreen;
let loadingProgress = 0;
const TOTAL_ASSETS = 3; // base
let totalAssets = TOTAL_ASSETS;
let loadedAssets = 0;

/* ========================= FÍSICA & MUNDO ========================= */
const worldOctree = new Octree();
const playerCollider = new Capsule(
  new THREE.Vector3(0, 0.35, 0),
  new THREE.Vector3(0, 1, 0),
  0.35
);
const playerVelocity = new THREE.Vector3();
const playerDirection = new THREE.Vector3();
let playerOnFloor = false;
const keyStates = {};
const GRAVITY = 30;

const staticMeshes = [];
const targetBoards = [];
const raycastTargets = [];
const alienHitMeshes = [];

let envBounds = null;



/* ========================= CONTROLES DE LUCES Y NIEBLA ========================= */
let directionalLight, ambientLight;
const lightControls = {
  intensity: 1.4,
  color: 0xffffff,
  posX: 10,
  posY: 20,
  posZ: 5
};
const fogControls = {
  near: 50,
  far: 200,
  color: 0x87CEEB
};
const skyControls = {
  isDay: true,
  dayColor: 0x87CEEB,
  nightColor: 0x000000
};

/* ========================= COMPORTAMIENTOS ========================= */
const SPAWN_DISTANCE = 25;
const APPROACH_IN = 18;
const APPROACH_OUT = 20;
const STOP_RANGE = 2.5;
const ALIEN_WALK_SPEED = 3.0;
const ALIEN_MAX_HEALTH = 2;
const CORPSE_SINK = 0.8;

/* ========================= ANIMACIONES ========================= */
const FBX_BASE = './assets/models/';
const BASE_MODEL = 'Mutant@Breathing Idle';

function validateAssetPath(path) {
  const normalizedPath = path.replace(/\\/g, '/').replace(/\/+/g, '/');
  if (normalizedPath.includes('../') || normalizedPath.includes('..\\')) {
    throw new Error('Path traversal attempt detected');
  }
  return normalizedPath;
}

/* Spawn predefinidos */
const SPAWN_POINTS = [
  new THREE.Vector3(28, 0, 26),
  new THREE.Vector3(34, 0, 24),
  new THREE.Vector3(24, 0, 22),
  new THREE.Vector3(36, 0, 18),
  new THREE.Vector3(36, 0, 12),
  new THREE.Vector3(-36, 0, 10),
  new THREE.Vector3(25, 0, 58),
  new THREE.Vector3(25, 0, 60)
];

const sharedClipCache = { Walk: null, React: null, Death: null, Attack: null };
const ANIM_FILES = {
  Walk: 'Mutant@Unarmed Walk Forward',
  React: 'Mutant@Standing React Large From Front',
  Death: 'Mutant@Standing Death Left 01',
  Attack: 'Mutant@Standing Melee Attack Downward'
};
const KEY_TO_ANIM = { Digit4: 'Death', Digit5: 'Attack' };

function sanitizeWalkClipRemoveRootTranslation(clip) {
  const ROOTS = ['Hips', 'mixamorigHips', 'Armature|Hips', 'Root', 'root', 'hips'];
  const newTracks = [];
  for (const track of clip.tracks) {
    const isPos = track.name.endsWith('.position') || track.name.endsWith('.Position');
    const belongsRoot = ROOTS.some(root =>
      track.name.startsWith(root + '.') || track.name.startsWith(root + '|')
    );
    if (isPos && belongsRoot) continue;
    newTracks.push(track);
  }
  if (newTracks.length !== clip.tracks.length) {
    const pruned = clip.clone();
    pruned.tracks = newTracks;
    return pruned;
  }
  return clip;
}

/* ========================= RAYCAST & PISO ========================= */
const _ray = new THREE.Raycaster();
function groundYAt(x, z, fromY = 200) {
  try {
    _ray.set(new THREE.Vector3(x, fromY, z), new THREE.Vector3(0, -1, 0));
    const hits = _ray.intersectObjects(staticMeshes, true);
    return hits.length ? hits[0].point.y : 0;
  } catch {
    return 0;
  }
}
function clampXZToEnv(v3, margin = 1) {
  if (!envBounds) return v3;
  v3.x = Math.min(Math.max(v3.x, envBounds.min.x + margin), envBounds.max.x - margin);
  v3.z = Math.min(Math.max(v3.z, envBounds.min.z + margin), envBounds.max.z - margin);
  return v3;
}
function findSafeSpawnNearXZ(pos, maxRadius = 2.25, rings = 4, steps = 16) {
  const R = 0.4, hStart = 0.35, hEnd = 1.8;
  const tryAt = (x, z) => {
    const y = groundYAt(x, z);
    const col = new Capsule(
      new THREE.Vector3(x, y + hStart, z),
      new THREE.Vector3(x, y + hEnd, z),
      R
    );
    const hit = worldOctree.capsuleIntersect(col);
    if (!hit) return { x, z, y };
    return null;
  };
  const clamped = clampXZToEnv(pos.clone());
  let res = tryAt(clamped.x, clamped.z);
  if (res) return res;
  for (let r = 1; r <= rings; r++) {
    const radius = (maxRadius / rings) * r;
    for (let i = 0; i < steps; i++) {
      const ang = (i / steps) * Math.PI * 2;
      const x = clamped.x + Math.cos(ang) * radius;
      const z = clamped.z + Math.sin(ang) * radius;
      const p = clampXZToEnv(new THREE.Vector3(x, 0, z));
      res = tryAt(p.x, p.z);
      if (res) return res;
    }
  }
  return { x: clamped.x, z: clamped.z, y: groundYAt(clamped.x, clamped.z) };
}

/* ========================= AUDIO ========================= */
let audioCtx = null;
let sfxGain = null;
const sfxBuffers = {};
const SFX = {
  shoot: './assets/sfx/shoot.wav',
  reload: './assets/sfx/reload.wav',
  empty: './assets/sfx/empty.wav',
  pickup: './assets/sfx/pickup.wav',
  hit: './assets/sfx/hit.wav',
  explosion: './assets/sfx/explosion.wav',
  alien_death: './assets/sfx/alien_death.wav',
  gameover: './assets/sfx/gameover.wav'
};

/* ========================= BACKGROUND AUDIO ========================= */
let bgMusic, ambientSound, menuSound;
let musicVolume = 0.3;
let ambientVolume = 0.2;

function initBackgroundAudio() {
  bgMusic = document.getElementById('bgMusic');
  ambientSound = document.getElementById('ambientSound');
  menuSound = document.getElementById('menuSound');
  
  if (bgMusic) {
    bgMusic.volume = musicVolume;
    bgMusic.addEventListener('canplaythrough', () => {
      bgMusic.play().catch(() => {});
    });
  }
  
  if (ambientSound) {
    ambientSound.volume = ambientVolume;
    ambientSound.addEventListener('canplaythrough', () => {
      ambientSound.play().catch(() => {});
    });
  }
  
  if (menuSound) {
    menuSound.volume = 0.4;
  }
}

function playMenuSound() {
  if (menuSound) {
    menuSound.currentTime = 0;
    menuSound.play().catch(() => {});
  }
}

function stopAllAudio() {
  if (bgMusic) bgMusic.pause();
  if (ambientSound) ambientSound.pause();
  if (menuSound) menuSound.pause();
}

function resumeAudio() {
  if (bgMusic) bgMusic.play().catch(() => {});
  if (ambientSound) ambientSound.play().catch(() => {});
}

/* ========================= SYNTHETIC AUDIO ========================= */
let bgMusicOsc, ambientOsc;

function createSyntheticBgMusic() {
  if (!audioCtx || bgMusicOsc) return;
  
  bgMusicOsc = audioCtx.createOscillator();
  const bgGain = audioCtx.createGain();
  
  bgMusicOsc.type = 'sine';
  bgMusicOsc.frequency.setValueAtTime(220, audioCtx.currentTime);
  bgGain.gain.setValueAtTime(0.02, audioCtx.currentTime);
  
  bgMusicOsc.connect(bgGain);
  bgGain.connect(audioCtx.destination);
  
  setInterval(() => {
    if (bgMusicOsc && audioCtx) {
      const notes = [220, 246.94, 261.63, 293.66, 329.63];
      const randomNote = notes[Math.floor(Math.random() * notes.length)];
      bgMusicOsc.frequency.exponentialRampToValueAtTime(randomNote, audioCtx.currentTime + 2);
    }
  }, 3000);
  
  bgMusicOsc.start();
}

function createSyntheticAmbient() {
  if (!audioCtx || ambientOsc) return;
  
  ambientOsc = audioCtx.createOscillator();
  const ambientGain = audioCtx.createGain();
  const filter = audioCtx.createBiquadFilter();
  
  ambientOsc.type = 'sawtooth';
  ambientOsc.frequency.setValueAtTime(60, audioCtx.currentTime);
  filter.type = 'lowpass';
  filter.frequency.setValueAtTime(200, audioCtx.currentTime);
  ambientGain.gain.setValueAtTime(0.015, audioCtx.currentTime);
  
  ambientOsc.connect(filter);
  filter.connect(ambientGain);
  ambientGain.connect(audioCtx.destination);
  
  setInterval(() => {
    if (ambientOsc && audioCtx) {
      const freq = 60 + Math.random() * 40;
      ambientOsc.frequency.exponentialRampToValueAtTime(freq, audioCtx.currentTime + 5);
    }
  }, 8000);
  
  ambientOsc.start();
}

function playSyntheticMenuSound() {
  if (!audioCtx) return;
  
  const osc = audioCtx.createOscillator();
  const gain = audioCtx.createGain();
  
  osc.type = 'square';
  osc.frequency.setValueAtTime(800, audioCtx.currentTime);
  osc.frequency.exponentialRampToValueAtTime(400, audioCtx.currentTime + 0.1);
  
  gain.gain.setValueAtTime(0.04, audioCtx.currentTime);
  gain.gain.exponentialRampToValueAtTime(0.005, audioCtx.currentTime + 0.2);
  
  osc.connect(gain);
  gain.connect(audioCtx.destination);
  
  osc.start();
  osc.stop(audioCtx.currentTime + 0.2);
}

function playSyntheticShootSound() {
  if (!audioCtx) return;
  
  // Sonido de disparo realista con múltiples componentes
  const noise = audioCtx.createBufferSource();
  const noiseBuffer = audioCtx.createBuffer(1, audioCtx.sampleRate * 0.1, audioCtx.sampleRate);
  const output = noiseBuffer.getChannelData(0);
  for (let i = 0; i < output.length; i++) {
    output[i] = Math.random() * 2 - 1;
  }
  noise.buffer = noiseBuffer;
  
  const filter = audioCtx.createBiquadFilter();
  filter.type = 'bandpass';
  filter.frequency.setValueAtTime(800, audioCtx.currentTime);
  filter.Q.setValueAtTime(5, audioCtx.currentTime);
  
  const gain = audioCtx.createGain();
  gain.gain.setValueAtTime(0.08, audioCtx.currentTime);
  gain.gain.exponentialRampToValueAtTime(0.005, audioCtx.currentTime + 0.08);
  
  noise.connect(filter);
  filter.connect(gain);
  gain.connect(audioCtx.destination);
  
  noise.start();
  noise.stop(audioCtx.currentTime + 0.08);
}

function playSyntheticAlienDeathSound() {
  if (!audioCtx) return;
  
  // Voz monstruosa que se queja al morir
  const osc1 = audioCtx.createOscillator();
  const osc2 = audioCtx.createOscillator();
  const lfo = audioCtx.createOscillator();
  const lfoGain = audioCtx.createGain();
  const filter = audioCtx.createBiquadFilter();
  const gain = audioCtx.createGain();
  
  // Oscilador principal - voz grave
  osc1.type = 'sawtooth';
  osc1.frequency.setValueAtTime(120, audioCtx.currentTime);
  osc1.frequency.exponentialRampToValueAtTime(80, audioCtx.currentTime + 1.0);
  
  // Oscilador secundario - armónicos
  osc2.type = 'triangle';
  osc2.frequency.setValueAtTime(240, audioCtx.currentTime);
  osc2.frequency.exponentialRampToValueAtTime(160, audioCtx.currentTime + 1.0);
  
  // LFO para modulación de queja
  lfo.type = 'sine';
  lfo.frequency.setValueAtTime(4, audioCtx.currentTime);
  lfoGain.gain.setValueAtTime(20, audioCtx.currentTime);
  
  // Filtro para simular cavidad vocal
  filter.type = 'lowpass';
  filter.frequency.setValueAtTime(800, audioCtx.currentTime);
  filter.frequency.exponentialRampToValueAtTime(300, audioCtx.currentTime + 1.0);
  filter.Q.setValueAtTime(3, audioCtx.currentTime);
  
  gain.gain.setValueAtTime(0.07, audioCtx.currentTime);
  gain.gain.exponentialRampToValueAtTime(0.005, audioCtx.currentTime + 1.0);
  
  // Conectar modulación
  lfo.connect(lfoGain);
  lfoGain.connect(osc1.frequency);
  
  osc1.connect(filter);
  osc2.connect(filter);
  filter.connect(gain);
  gain.connect(audioCtx.destination);
  
  lfo.start();
  osc1.start();
  osc2.start();
  lfo.stop(audioCtx.currentTime + 1.0);
  osc1.stop(audioCtx.currentTime + 1.0);
  osc2.stop(audioCtx.currentTime + 1.0);
}

function playSyntheticWalkSound() {
  if (!audioCtx) return;
  
  // Sonido de pasos realista con ruido filtrado
  const noise = audioCtx.createBufferSource();
  const noiseBuffer = audioCtx.createBuffer(1, audioCtx.sampleRate * 0.15, audioCtx.sampleRate);
  const output = noiseBuffer.getChannelData(0);
  for (let i = 0; i < output.length; i++) {
    output[i] = (Math.random() * 2 - 1) * Math.exp(-i / (audioCtx.sampleRate * 0.05));
  }
  noise.buffer = noiseBuffer;
  
  const filter = audioCtx.createBiquadFilter();
  filter.type = 'lowpass';
  filter.frequency.setValueAtTime(300 + Math.random() * 200, audioCtx.currentTime);
  filter.Q.setValueAtTime(2, audioCtx.currentTime);
  
  const gain = audioCtx.createGain();
  gain.gain.setValueAtTime(0.03, audioCtx.currentTime);
  gain.gain.exponentialRampToValueAtTime(0.005, audioCtx.currentTime + 0.12);
  
  noise.connect(filter);
  filter.connect(gain);
  gain.connect(audioCtx.destination);
  
  noise.start();
  noise.stop(audioCtx.currentTime + 0.12);
}

function playSyntheticReloadSound() {
  if (!audioCtx) return;
  
  // Sonido de recarga realista con múltiples fases
  // Fase 1: Expulsión del cargador
  const noise1 = audioCtx.createBufferSource();
  const buffer1 = audioCtx.createBuffer(1, audioCtx.sampleRate * 0.2, audioCtx.sampleRate);
  const output1 = buffer1.getChannelData(0);
  for (let i = 0; i < output1.length; i++) {
    output1[i] = (Math.random() * 2 - 1) * 0.5;
  }
  noise1.buffer = buffer1;
  
  const filter1 = audioCtx.createBiquadFilter();
  filter1.type = 'highpass';
  filter1.frequency.setValueAtTime(400, audioCtx.currentTime);
  
  const gain1 = audioCtx.createGain();
  gain1.gain.setValueAtTime(0.05, audioCtx.currentTime);
  gain1.gain.exponentialRampToValueAtTime(0.005, audioCtx.currentTime + 0.2);
  
  // Fase 2: Inserción del nuevo cargador
  const noise2 = audioCtx.createBufferSource();
  const buffer2 = audioCtx.createBuffer(1, audioCtx.sampleRate * 0.3, audioCtx.sampleRate);
  const output2 = buffer2.getChannelData(0);
  for (let i = 0; i < output2.length; i++) {
    output2[i] = (Math.random() * 2 - 1) * 0.3;
  }
  noise2.buffer = buffer2;
  
  const filter2 = audioCtx.createBiquadFilter();
  filter2.type = 'bandpass';
  filter2.frequency.setValueAtTime(600, audioCtx.currentTime + 0.5);
  
  const gain2 = audioCtx.createGain();
  gain2.gain.setValueAtTime(0.04, audioCtx.currentTime + 0.5);
  gain2.gain.exponentialRampToValueAtTime(0.005, audioCtx.currentTime + 0.8);
  
  noise1.connect(filter1);
  filter1.connect(gain1);
  gain1.connect(audioCtx.destination);
  
  noise2.connect(filter2);
  filter2.connect(gain2);
  gain2.connect(audioCtx.destination);
  
  noise1.start();
  noise1.stop(audioCtx.currentTime + 0.2);
  noise2.start(audioCtx.currentTime + 0.5);
  noise2.stop(audioCtx.currentTime + 0.8);
}

function playSyntheticPickupSound() {
  if (!audioCtx) return;
  
  // Sonido de pickup estilo Halo - tecnológico y satisfactorio
  const osc = audioCtx.createOscillator();
  const lfo = audioCtx.createOscillator();
  const lfoGain = audioCtx.createGain();
  const filter = audioCtx.createBiquadFilter();
  const gain = audioCtx.createGain();
  const delay = audioCtx.createDelay();
  const delayGain = audioCtx.createGain();
  
  // Oscilador principal
  osc.type = 'square';
  osc.frequency.setValueAtTime(800, audioCtx.currentTime);
  osc.frequency.exponentialRampToValueAtTime(1600, audioCtx.currentTime + 0.3);
  
  // LFO para modulación
  lfo.type = 'sine';
  lfo.frequency.setValueAtTime(15, audioCtx.currentTime);
  lfoGain.gain.setValueAtTime(100, audioCtx.currentTime);
  
  // Filtro resonante
  filter.type = 'bandpass';
  filter.frequency.setValueAtTime(1200, audioCtx.currentTime);
  filter.Q.setValueAtTime(10, audioCtx.currentTime);
  
  // Delay para efecto espacial
  delay.delayTime.setValueAtTime(0.1, audioCtx.currentTime);
  delayGain.gain.setValueAtTime(0.3, audioCtx.currentTime);
  
  gain.gain.setValueAtTime(0.06, audioCtx.currentTime);
  gain.gain.exponentialRampToValueAtTime(0.005, audioCtx.currentTime + 0.4);
  
  // Conectar modulación
  lfo.connect(lfoGain);
  lfoGain.connect(osc.frequency);
  
  // Conectar señal principal
  osc.connect(filter);
  filter.connect(gain);
  gain.connect(audioCtx.destination);
  
  // Conectar delay
  filter.connect(delay);
  delay.connect(delayGain);
  delayGain.connect(audioCtx.destination);
  
  lfo.start();
  osc.start();
  lfo.stop(audioCtx.currentTime + 0.4);
  osc.stop(audioCtx.currentTime + 0.4);
}
async function ensureAudio() {
  try {
    if (!audioCtx) {
      audioCtx = new (window.AudioContext || window.webkitAudioContext)();
      sfxGain = audioCtx.createGain();
      sfxGain.gain.value = 0.5;
      sfxGain.connect(audioCtx.destination);
      // Preload (ignora errores si no existen)
      Object.entries(SFX).forEach(([key, url]) => {
        fetch(url).then(r => r.arrayBuffer()).then(ab => audioCtx.decodeAudioData(ab)).then(buf => {
          sfxBuffers[key] = buf;
        }).catch(()=>{});
      });
    } else if (audioCtx.state === 'suspended') {
      await audioCtx.resume();
    }
  } catch {}
}
function playSfx(name, volume = 0.6, rate = 1) {
  try {
    if (!audioCtx || audioCtx.state === 'suspended') return;
    const buf = sfxBuffers[name];
    if (buf) {
      const src = audioCtx.createBufferSource();
      src.buffer = buf;
      const gain = audioCtx.createGain();
      gain.gain.value = volume;
      src.playbackRate.value = rate;
      src.connect(gain).connect(sfxGain);
      src.start();
    } else {
      // beep fallback
      const osc = audioCtx.createOscillator();
      const gain = audioCtx.createGain();
      gain.gain.value = 0.0001;
      osc.frequency.value = name === 'empty' ? 220 : (name === 'pickup' ? 880 : 440);
      osc.connect(gain).connect(sfxGain);
      osc.start();
      setTimeout(() => { try { osc.stop(); } catch {} }, 120);
    }
  } catch {}
}



/* ========================= SPAWNERS ========================= */
function setPlayerSpawnInFrontOf(alien, distance = SPAWN_DISTANCE) {
  const forward = new THREE.Vector3(0, 0, 1).applyQuaternion(alien.quaternion).normalize();
  const spawnPos = alien.position.clone().add(forward.multiplyScalar(distance));
  playerCollider.start.set(spawnPos.x, 0.35, spawnPos.z);
  playerCollider.end.set(spawnPos.x, 1.0, spawnPos.z);
  camera.position.copy(playerCollider.end);
  camera.lookAt(alien.position.x, camera.position.y, alien.position.z);
}

async function spawnAlienAt(pos, makePlayerFaceThisOne = false, phase = 0) {
  return new Promise((resolve) => {
    const loader = new FBXLoader();
    const url = validateAssetPath(FBX_BASE + BASE_MODEL + '.fbx');
    loader.load(url, async (group) => {
      const alien = group;
      scene.add(alien);
      alien.scale.set(0.01, 0.01, 0.01);
      const safe = findSafeSpawnNearXZ(pos);
      const y = safe.y;
      alien.position.set(safe.x, y, safe.z);
      const mixer = new THREE.AnimationMixer(alien);
      mixers.push(mixer);
      let baseClip = null, idleAction = null, walkAction = null, currentAction = null;
      if (alien.animations && alien.animations.length) {
        baseClip = alien.animations[0];
        idleAction = mixer.clipAction(baseClip);
        idleAction.reset();
        idleAction.setLoop(THREE.LoopRepeat, Infinity);
        idleAction.enabled = true;
        idleAction.setEffectiveWeight(1);
        idleAction.play();
        if (!sharedClipCache.Walk) {
          const walkLoader = new FBXLoader();
          try {
            const walkUrl = validateAssetPath(FBX_BASE + ANIM_FILES.Walk + '.fbx');
            const walkFbx = await walkLoader.loadAsync(walkUrl);
            if (walkFbx.animations && walkFbx.animations.length) {
              const rawWalk = walkFbx.animations[0];
              sharedClipCache.Walk = sanitizeWalkClipRemoveRootTranslation(rawWalk);
            }
          } catch {}
        }
        if (sharedClipCache.Walk) {
          walkAction = mixer.clipAction(sharedClipCache.Walk);
          walkAction.setLoop(THREE.LoopRepeat, Infinity);
          walkAction.enabled = true;
          walkAction.setEffectiveWeight(0);
          walkAction.play();
          walkAction.syncWith(idleAction);
        }
        currentAction = idleAction;
      }
      const localAlienMeshes = [];
      alien.traverse((child) => {
        if (child.isMesh) {
          child.castShadow = true;
          child.receiveShadow = true;
          child.userData.isAlien = true;
          localAlienMeshes.push(child);
        }
      });
      alienHitMeshes.push(...localAlienMeshes);
      raycastTargets.push(...localAlienMeshes);
      alien.userData.hitMeshes = localAlienMeshes;
      const collider = new Capsule(
        new THREE.Vector3(safe.x, y + 0.35, safe.z),
        new THREE.Vector3(safe.x, y + 1.8, safe.z),
        0.4
      );
      const velocity = new THREE.Vector3(0, 0, 0);
      alien.userData = {
        ...alien.userData,
        health: ALIEN_MAX_HEALTH,
        isAlive: true,
        isAlien: true,
        isPumpkin: false,
        lastShot: 0,
        lastMeleeAttack: 0,
        hitCount: 0,
        onGround: true,
        corpseSettled: true,
        collider, velocity, mixer, baseClip, idleAction, walkAction, currentAction,
        walkWeight: 0, isApproaching: false, lastAttackTime: 0, phase: phase & 1, dropGiven: false
      };
      aliens.push(alien);
      if (makePlayerFaceThisOne) setPlayerSpawnInFrontOf(alien, SPAWN_DISTANCE);
      updateLoadingProgress();
      resolve(alien);
    }, undefined, (err) => {
      console.error('Error cargando modelo base:', err);
      updateLoadingProgress();
      resolve(null);
    });
  });
}

async function spawnPumpkinAlienAt(pos, phase = 0) {
  return new Promise((resolve) => {
    const loader = new FBXLoader();
    const url = validateAssetPath(FBX_BASE + 'Pumpkinhulk L Shaw@Firing Rifle.fbx');
    loader.load(url, async (group) => {
      const alien = group;
      scene.add(alien);
      alien.scale.set(0.01, 0.01, 0.01);
      const safe = findSafeSpawnNearXZ(pos);
      alien.position.set(safe.x, safe.y, safe.z);
      // Pistola dummy
      const pistol = new THREE.Group();
      const barrel = new THREE.Mesh(new THREE.CylinderGeometry(0.008, 0.008, 0.12, 8), new THREE.MeshPhongMaterial({ color: 0x1a1a1a }));
      barrel.rotation.z = Math.PI / 2; pistol.add(barrel);
      const grip = new THREE.Mesh(new THREE.BoxGeometry(0.02, 0.06, 0.03), new THREE.MeshPhongMaterial({ color: 0x2a2a2a }));
      grip.position.set(-0.03, -0.02, 0); pistol.add(grip);
      let rightHand = null;
      alien.traverse(c => {
        if (c.name && (c.name.toLowerCase().includes('hand') || c.name.toLowerCase().includes('mano'))) rightHand = c;
      });
      if (rightHand) { pistol.position.set(0,0,0); pistol.rotation.set(0, Math.PI/2, 0); pistol.scale.set(100,100,100); rightHand.add(pistol); }
      else { pistol.position.set(0.5, 1.2, 0.3); pistol.scale.set(100,100,100); alien.add(pistol); }
      const mixer = new THREE.AnimationMixer(alien);
      mixers.push(mixer);
      let baseClip = null, idleAction = null, walkAction = null, currentAction = null;
      if (alien.animations && alien.animations.length) {
        baseClip = alien.animations[0];
        idleAction = mixer.clipAction(baseClip);
        idleAction.reset(); idleAction.setLoop(THREE.LoopRepeat, Infinity);
        idleAction.enabled = true; idleAction.setEffectiveWeight(1); idleAction.play();
        currentAction = idleAction;
        if (!sharedClipCache.Walk) {
          const wl = new FBXLoader();
          try {
            const wf = await wl.loadAsync(FBX_BASE + ANIM_FILES.Walk + '.fbx');
            if (wf.animations && wf.animations.length) sharedClipCache.Walk = sanitizeWalkClipRemoveRootTranslation(wf.animations[0]);
          } catch {}
        }
        if (sharedClipCache.Walk) {
          walkAction = mixer.clipAction(sharedClipCache.Walk);
          walkAction.setLoop(THREE.LoopRepeat, Infinity);
          walkAction.enabled = true; walkAction.setEffectiveWeight(0); walkAction.play(); walkAction.syncWith(idleAction);
        }
      }
      const localAlienMeshes = [];
      alien.traverse((child) => {
        if (child.isMesh) {
          child.castShadow = true; child.receiveShadow = true;
          child.userData.isAlien = true; localAlienMeshes.push(child);
        }
      });
      alienHitMeshes.push(...localAlienMeshes);
      raycastTargets.push(...localAlienMeshes);
      alien.userData.hitMeshes = localAlienMeshes;
      const collider = new Capsule(
        new THREE.Vector3(safe.x, safe.y + 0.35, safe.z),
        new THREE.Vector3(safe.x, safe.y + 1.8, safe.z),
        0.4
      );
      const velocity = new THREE.Vector3();
      alien.userData = {
        ...alien.userData,
        health: ALIEN_MAX_HEALTH,
        isAlive: true,
        isAlien: true,
        isPumpkin: true,
        lastShot: 0, lastMeleeAttack: 0, hitCount: 0,
        onGround: true, corpseSettled: true, collider, velocity,
        mixer, baseClip, idleAction, walkAction, currentAction, walkWeight: 0,
        isApproaching: false, lastAttackTime: 0, phase: phase & 1, pistol, dropGiven: false
      };
      aliens.push(alien);
      updateLoadingProgress();
      resolve(alien);
    }, undefined, (err) => {
      console.error('Error cargando Pumpkin alien:', err);
      updateLoadingProgress();
      resolve(null);
    });
  });
}

async function spawnAliens() {
  const config = LEVEL_CONFIG[currentLevel];
  const initialSpawn = Math.min(config.maxAliens, 5);
  totalAssets = TOTAL_ASSETS + initialSpawn * 2;
  
  for (let i = 0; i < initialSpawn; i++) {
    const spawnPoint = SPAWN_POINTS[i % SPAWN_POINTS.length];
    if (Math.random() > 0.6) {
      await spawnPumpkinAlienAt(spawnPoint, i);
    } else {
      await spawnAlienAt(spawnPoint, i === 0, i);
    }
  }
  
  // Sistema de spawn continuo
  startAlienSpawner();
}

let alienSpawner;
function startAlienSpawner() {
  if (alienSpawner) clearInterval(alienSpawner);
  
  const config = LEVEL_CONFIG[currentLevel];
  alienSpawner = setInterval(() => {
    if (gameOver) {
      clearInterval(alienSpawner);
      return;
    }
    
    const aliveAliens = aliens.filter(a => a.userData.isAlive).length;
    const remainingToKill = config.aliensToKill - aliensKilled;
    
    if (aliveAliens < config.maxAliens && remainingToKill > 0) {
      const spawnPoint = SPAWN_POINTS[Math.floor(Math.random() * SPAWN_POINTS.length)];
      if (Math.random() > 0.7) {
        spawnPumpkinAlienAt(spawnPoint, Date.now() % 100);
      } else {
        spawnAlienAt(spawnPoint, false, Date.now() % 100);
      }
    }
  }, config.spawnRate);
}

/* ========================= ANIM HELPERS ========================= */
function crossfadeToClipFor(alien, clip) {
  const mixer = alien.userData.mixer;
  const currentAction = alien.userData.currentAction;
  const nextAction = mixer.clipAction(clip);
  if (currentAction && currentAction.getClip() === clip) return;
  nextAction.reset(); nextAction.setLoop(THREE.LoopRepeat, Infinity);
  nextAction.enabled = true; nextAction.setEffectiveWeight(1); nextAction.play();
  if (currentAction && currentAction !== nextAction) currentAction.crossFadeTo(nextAction, 0.6, true);
  alien.userData.currentAction = nextAction;
}
function playBaseFor(alien) {
  const { mixer, baseClip, currentAction } = alien.userData;
  if (!mixer || !baseClip) return;
  if (currentAction && currentAction.getClip() !== baseClip) {
    const baseAct = mixer.clipAction(baseClip);
    baseAct.enabled = true; baseAct.setEffectiveWeight(1); baseAct.play();
    currentAction.crossFadeTo(baseAct, 0.5, true);
    alien.userData.currentAction = baseAct;
  }
}
function loadClipShared(name, onReady) {
  if (sharedClipCache[name]) { onReady(sharedClipCache[name]); return; }
  const loader = new FBXLoader();
  const file = ANIM_FILES[name];
  try {
    const url = validateAssetPath(FBX_BASE + file + '.fbx');
    loader.load(url, (fbx) => {
      try {
        const c = sanitizeWalkClipRemoveRootTranslation(fbx.animations[0]);
        sharedClipCache[name] = c; onReady(c);
      } catch (e) { console.warn('Clip err:', e); }
    }, undefined, (e) => {
      console.warn('Load anim err:', e);
      const alt = file.includes('Stading') ? file.replace('Stading', 'Standing')
        : file.includes('Standing') ? file.replace('Standing', 'Stading') : null;
      if (!alt) return;
      try {
        const altUrl = validateAssetPath(FBX_BASE + alt + '.fbx');
        loader.load(altUrl, (fbx2) => {
          try {
            const c2 = sanitizeWalkClipRemoveRootTranslation(fbx2.animations[0]);
            sharedClipCache[name] = c2; onReady(c2);
          } catch {}
        });
      } catch {}
    });
  } catch {}
}
function playAnimationFor(alien, animName) {
  const mixer = alien.userData.mixer;
  if (!mixer) return;
  if (animName === 'Walk') return;
  const useClip = (clip) => {
    const { idleAction, walkAction } = alien.userData;
    if (animName === 'Attack') {
      const attackAction = mixer.clipAction(clip);
      attackAction.reset(); attackAction.setLoop(THREE.LoopOnce, 1);
      attackAction.clampWhenFinished = true; attackAction.enabled = true;
      attackAction.setEffectiveWeight(1); attackAction.play();
      const currentAction = alien.userData.currentAction;
      if (currentAction && currentAction !== attackAction) currentAction.crossFadeTo(attackAction, 0.2, true);
      alien.userData.currentAction = attackAction;
      const onFinish = (e) => {
        if (e.action === attackAction) {
          const mixerRef = alien.userData.mixer;
          mixerRef.removeEventListener('finished', onFinish);
          if (idleAction) { idleAction.enabled = true; idleAction.play(); }
          alien.userData.currentAction = idleAction;
        }
      };
      mixer.addEventListener('finished', onFinish);
      return;
    }
    if (animName === 'Death') {
      alien.userData.isAlive = false; alien.userData.isAttacking = false;
      alien.userData.onGround = false; alien.userData.corpseSettled = false;
      if (idleAction) { idleAction.stop(); idleAction.setEffectiveWeight(0); }
      if (walkAction) { walkAction.stop(); walkAction.setEffectiveWeight(0); }
      const deathAction = mixer.clipAction(clip);
      deathAction.reset(); deathAction.setLoop(THREE.LoopOnce, 1);
      deathAction.clampWhenFinished = true; deathAction.enabled = true;
      deathAction.setEffectiveWeight(1); deathAction.play();
      const currentAction = alien.userData.currentAction;
      if (currentAction && currentAction !== deathAction) currentAction.crossFadeTo(deathAction, 0.3, true);
      alien.userData.currentAction = deathAction;
      return;
    }
    crossfadeToClipFor(alien, clip);
  };
  if (sharedClipCache[animName]) useClip(sharedClipCache[animName]);
  else loadClipShared(animName, useClip);
}

/* ========================= MINIMAPA ========================= */
let miniCanvas, miniCtx;
const MINI_SIZE = 160;
let miniAccum = 0;

function createMinimap() {
  miniCanvas = document.createElement('canvas');
  miniCanvas.width = MINI_SIZE; miniCanvas.height = MINI_SIZE;
  miniCanvas.style.position = 'fixed';
  miniCanvas.style.right = '16px';
  miniCanvas.style.bottom = '16px';
  miniCanvas.style.background = 'rgba(0,0,0,0.6)';
  miniCanvas.style.border = '2px solid rgba(255,255,255,0.4)';
  miniCanvas.style.borderRadius = '8px';
  miniCanvas.style.zIndex = '1001';
  miniCtx = miniCanvas.getContext('2d');
  document.body.appendChild(miniCanvas);
}
function worldXZToMini(x, z) {
  if (!envBounds) return { x: 0, y: 0 };
  const w = envBounds.max.x - envBounds.min.x || 1;
  const h = envBounds.max.z - envBounds.min.z || 1;
  const nx = (x - envBounds.min.x) / w;
  const nz = (z - envBounds.min.z) / h;
  return { x: nx * MINI_SIZE, y: (1 - nz) * MINI_SIZE };
}
function drawMiniGrid() {
  miniCtx.strokeStyle = 'rgba(255,255,255,0.15)';
  miniCtx.lineWidth = 1;
  const step = MINI_SIZE / 4;
  for (let i = 1; i < 4; i++) {
    miniCtx.beginPath(); miniCtx.moveTo(i * step, 0); miniCtx.lineTo(i * step, MINI_SIZE); miniCtx.stroke();
    miniCtx.beginPath(); miniCtx.moveTo(0, i * step); miniCtx.lineTo(MINI_SIZE, i * step); miniCtx.stroke();
  }
}
function updateMinimap() {
  if (!miniCtx) return;
  miniCtx.clearRect(0, 0, MINI_SIZE, MINI_SIZE);
  miniCtx.fillStyle = 'rgba(0,0,0,0.6)'; miniCtx.fillRect(0, 0, MINI_SIZE, MINI_SIZE);
  drawMiniGrid();
  for (const a of aliens) {
    const p = worldXZToMini(a.position.x, a.position.z);
    miniCtx.beginPath(); miniCtx.arc(p.x, p.y, 4, 0, Math.PI * 2);
    miniCtx.fillStyle = a.userData.isAlive ? '#ff3b3b' : 'rgba(220,220,220,0.9)'; miniCtx.fill();
  }
  const pj = worldXZToMini(playerCollider.start.x, playerCollider.start.z);
  const dir = new THREE.Vector3(); camera.getWorldDirection(dir);
  const ang = Math.atan2(-dir.z, dir.x);
  miniCtx.save(); miniCtx.translate(pj.x, pj.y); miniCtx.rotate(-ang);
  miniCtx.beginPath(); miniCtx.moveTo(0, -8); miniCtx.lineTo(6, 6); miniCtx.lineTo(-6, 6); miniCtx.closePath();
  miniCtx.fillStyle = '#25c6ff'; miniCtx.fill(); miniCtx.restore();
}

/* ========================= INICIO ========================= */
showLoadingScreen();

function init() {
  const canvas = document.getElementById('c') || document.createElement('canvas');
  if (!document.getElementById('c')) { canvas.id = 'c'; canvas.style.display = 'none'; document.body.appendChild(canvas); }
  renderer = new THREE.WebGLRenderer({ canvas, antialias: true });
  renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 1.0));
  renderer.setSize(window.innerWidth, window.innerHeight);
  renderer.shadowMap.enabled = true; renderer.shadowMap.type = THREE.PCFSoftShadowMap;
  renderer.outputColorSpace = THREE.SRGBColorSpace;

  scene = new THREE.Scene();
  scene.background = new THREE.Color(0x87CEEB);
  scene.fog = new THREE.Fog(0x87CEEB, 50, 200);

  camera = new THREE.PerspectiveCamera(75, window.innerWidth / window.innerHeight, 0.1, 2000);
  camera.rotation.order = 'YXZ';
  camera.position.copy(playerCollider.end);
  scene.add(camera);

  // Luces
  ambientLight = new THREE.AmbientLight(0x6688cc, 0.8);
  scene.add(ambientLight);
  directionalLight = new THREE.DirectionalLight(lightControls.color, lightControls.intensity);
  directionalLight.position.set(lightControls.posX, lightControls.posY, lightControls.posZ);
  directionalLight.castShadow = true;
  directionalLight.shadow.mapSize.set(1024, 1024);
  directionalLight.shadow.camera.near = 0.1; directionalLight.shadow.camera.far = 60;
  directionalLight.shadow.camera.left = -25; directionalLight.shadow.camera.right = 25;
  directionalLight.shadow.camera.top = 25; directionalLight.shadow.camera.bottom = -25;
  directionalLight.shadow.normalBias = 0.02; directionalLight.shadow.bias = -0.0005;
  scene.add(directionalLight);
  const fill = new THREE.DirectionalLight(0x88aaff, 0.6);
  fill.position.set(-10, 15, -5); scene.add(fill);
  scene.add(new THREE.HemisphereLight(0x87CEEB, 0x444444, 0.5));

  // Solo objetivos y crosshair durante loading
  createTargets();
  createCrosshair();
  
  // Aplicar configuración inicial del nivel
  applyLevelEnvironment();

  // Eventos
  document.addEventListener('click', () => {
    ensureAudio();
    createSyntheticBgMusic();
    createSyntheticAmbient();
    document.body.requestPointerLock();
  });
  document.addEventListener('mousedown', onMouseDown);
  document.addEventListener('keydown', (e) => {
    keyStates[e.code] = true;
    const animKey = KEY_TO_ANIM[e.code];
    if (animKey && aliens[0]) playAnimationFor(aliens[0], animKey);
    if (e.code === 'Digit3' && aliens[0]) playBaseFor(aliens[0]);
    
    // Control de recarga
    if (e.code === 'KeyR') { 
      console.log('Tecla R presionada'); 
      if (leftHand) {
        console.log('Ejecutando animación de recarga');
        // Animación más visible
        const originalPos = leftHand.position.clone();
        const originalRot = leftHand.rotation.clone();
        leftHand.position.set(-0.1, -0.2, -0.2);
        leftHand.rotation.set(-1, 0.5, -0.5);
        playSfx('reload', 0.35);
        setTimeout(() => {
          leftHand.position.copy(originalPos);
          leftHand.rotation.copy(originalRot);
        }, 1200);
      } else {
        console.log('leftHand no está inicializada aún');
      }
    }
    
    // Controles de luces
    if (e.code === 'KeyQ') { lightControls.intensity = Math.max(0, lightControls.intensity - 0.2); updateLighting(); }
    if (e.code === 'KeyE') { lightControls.intensity = Math.min(3, lightControls.intensity + 0.2); updateLighting(); }
    if (e.code === 'KeyT') { lightControls.color = lightControls.color === 0xffffff ? 0xff0000 : (lightControls.color === 0xff0000 ? 0x00ff00 : 0xffffff); updateLighting(); }
    
    // Controles de niebla
    if (e.code === 'KeyF') { fogControls.near = Math.max(10, fogControls.near - 10); updateFog(); }
    if (e.code === 'KeyG') { fogControls.near = Math.min(100, fogControls.near + 10); updateFog(); }
    if (e.code === 'KeyH') { fogControls.far = Math.max(50, fogControls.far - 20); updateFog(); }
    if (e.code === 'KeyJ') { fogControls.far = Math.min(400, fogControls.far + 20); updateFog(); }
    
    // Controles de día/noche
    if (e.code === 'KeyN') { skyControls.isDay = !skyControls.isDay; updateSky(); }
    
    // Teletransporte al techo (Tecla B)
    if (e.code === 'KeyB') {
      const rooftopY = 25;
      const rooftopX = 25;
      const rooftopZ = 58;
      playerCollider.start.set(rooftopX, rooftopY + 0.35, rooftopZ);
      playerCollider.end.set(rooftopX, rooftopY + 1.0, rooftopZ);
      camera.position.copy(playerCollider.end);
      playerVelocity.set(0, 0, 0);
    }
  });
  document.addEventListener('keyup', (e) => (keyStates[e.code] = false));
  document.addEventListener('mousemove', onMouseMove);
  window.addEventListener('resize', onResize);
}

function setPlayerStartSafeFromAliens(minDistance = 14) {
  // Iniciar en el techo cerca de los aliens
  const rooftopY = 25;
  const rooftopX = 25;
  const rooftopZ = 58;
  playerCollider.start.set(rooftopX, rooftopY + 0.35, rooftopZ);
  playerCollider.end.set(rooftopX, rooftopY + 1.0, rooftopZ);
  camera.position.copy(playerCollider.end);
  camera.rotation.set(0, 0, 0);
}

function setPlayerStartElsewhere() {
  const rooftopY = 25;
  const rooftopX = 25;
  const rooftopZ = 58;
  playerCollider.start.set(rooftopX, rooftopY + 0.35, rooftopZ);
  playerCollider.end.set(rooftopX, rooftopY + 1.0, rooftopZ);
  camera.position.copy(playerCollider.end);
  camera.rotation.set(0, 0, 0);
}

/* ========================= LOADING ========================= */
function showLoadingScreen() {
  // Pantalla de video
  videoScreen = document.createElement('div');
  videoScreen.style.cssText = `
    position: fixed; top: 0; left: 0; width: 100%; height: 100%;
    background: #000; z-index: 1000;`;
  
  const video = document.createElement('video');
  video.src = './assets/video/intro.mp4';
  video.autoplay = true;
  video.muted = true;
  video.playbackRate = 0.7;
  video.style.cssText = `
    position: absolute; top: 0; left: 0; width: 100%; height: 100%;
    object-fit: cover;`;
  
  video.addEventListener('ended', showActualLoadingScreen);
  videoScreen.appendChild(video);
  document.body.appendChild(videoScreen);
}

function showActualLoadingScreen() {
  if (videoScreen) {
    videoScreen.style.display = 'none';
  }
  
  loadingScreen = document.createElement('div');
  loadingScreen.style.cssText = `
    position: fixed; top: 0; left: 0; width: 100%; height: 100%;
    background: #000; color: #fff; display: flex; flex-direction: column;
    justify-content: center; align-items: center; z-index: 1000;
    font-family: 'Arial', sans-serif;`;
  
  loadingScreen.innerHTML = `
    <h1 style="font-size: 3em; margin-bottom: 20px; text-shadow: 0 0 20px #00ff00;">ALIEN HUNTER</h1>
    <p style="font-size: 1.2em; margin-bottom: 30px;">Cargando escenario...</p>
    <div style="width: 300px; height: 20px; border: 2px solid #00ff00; border-radius: 10px; overflow: hidden;">
      <div id="loading-bar" style="width: 0%; height: 100%; background: linear-gradient(90deg, #00ff00, #00aa00); transition: width 0.3s;"></div>
    </div>
    <p id="loading-text" style="margin-top: 15px;">Cargando... 0%</p>`;
  
  document.body.appendChild(loadingScreen);
  init();
  loadAllAssets().then(() => {
    setPlayerStartSafeFromAliens(14);
    animate();
    setTimeout(() => {
      hideLoadingScreen();
    }, 8000);
  });
}
function updateLoadingProgress() {
  loadedAssets++;
  loadingProgress = (loadedAssets / totalAssets) * 100;
  const bar = document.getElementById('loading-bar');
  const text = document.getElementById('loading-text');
  if (bar) bar.style.width = loadingProgress + '%';
  if (text) text.textContent = `Cargando... ${Math.round(loadingProgress)}%`;
}
function hideLoadingScreen() {
  if (videoScreen && videoScreen.parentNode) {
    videoScreen.parentNode.removeChild(videoScreen);
    videoScreen = null;
  }
  if (loadingScreen && loadingScreen.parentNode) {
    loadingScreen.style.opacity = '0';
    loadingScreen.style.transition = 'opacity 0.5s';
    setTimeout(() => {
      try {
        if (loadingScreen && loadingScreen.parentNode) {
          loadingScreen.parentNode.removeChild(loadingScreen);
          loadingScreen = null;
        }
        showGameRules();
      } catch {}
    }, 500);
  }
}

function showGameRules() {
  const rulesScreen = document.createElement('div');
  rulesScreen.id = 'game-rules';
  rulesScreen.style.cssText = `
    position: fixed; top: 0; left: 0; width: 100%; height: 100%;
    background: linear-gradient(135deg, #0a0a0a, #1a1a2e);
    color: #00ffff; display: flex; flex-direction: column;
    justify-content: center; align-items: center; z-index: 1000;
    font-family: 'Orbitron', 'Courier New', monospace;
  `;
  
  rulesScreen.innerHTML = `
    <div style="max-width: 600px; text-align: center; padding: 40px;">
      <h1 style="font-size: 48px; margin-bottom: 30px; color: #00ff00; text-shadow: 0 0 20px #00ff00;">ALIEN HUNTER</h1>
      
      <div style="background: rgba(0,0,0,0.7); padding: 30px; border-radius: 15px; border: 2px solid #00ffff; margin-bottom: 30px;">
        <h2 style="color: #ff6b6b; margin-bottom: 20px; font-size: 24px;">🎯 OBJETIVO</h2>
        <p style="font-size: 16px; line-height: 1.6; margin-bottom: 20px;">Elimina todos los aliens en 3 niveles progresivos. Sobrevive y completa la misión.</p>
        
        <h2 style="color: #4ecdc4; margin-bottom: 15px; font-size: 20px;">🎮 CONTROLES</h2>
        <div style="display: grid; grid-template-columns: 1fr 1fr; gap: 10px; font-size: 14px; text-align: left;">
          <div>🏃 WASD - Mover</div>
          <div>🖱️ Mouse - Apuntar</div>
          <div>🔫 Click - Disparar</div>
          <div>🔄 R - Recargar</div>
          <div>🚀 Espacio - Saltar</div>
          <div>🎯 B - Ir al techo</div>
        </div>
        
        <h2 style="color: #feca57; margin: 20px 0 15px 0; font-size: 20px;">📊 NIVELES</h2>
        <div style="font-size: 14px; text-align: left;">
          <div>🌅 Nivel 1: Día normal (10 aliens)</div>
          <div>🌙 Nivel 2: Noche oscura (15 aliens)</div>
          <div>🌫️ Nivel 3: Niebla densa (20 aliens)</div>
        </div>
      </div>
      
      <button id="start-game-btn" style="
        padding: 15px 40px; font-size: 20px; font-weight: bold;
        background: linear-gradient(45deg, #00ff00, #00aa00);
        color: #000; border: none; border-radius: 25px;
        cursor: pointer; font-family: 'Orbitron', monospace;
        box-shadow: 0 0 20px rgba(0,255,0,0.5);
        transition: all 0.3s ease;
      " onmouseover="this.style.transform='scale(1.1)'" onmouseout="this.style.transform='scale(1)'">
        ⚡ INICIAR MISIÓN ⚡
      </button>
    </div>
  `;
  
  document.body.appendChild(rulesScreen);
  
  document.getElementById('start-game-btn').addEventListener('click', () => {
    playSyntheticMenuSound();
    rulesScreen.style.opacity = '0';
    rulesScreen.style.transition = 'opacity 0.5s';
    setTimeout(() => {
      if (rulesScreen.parentNode) {
        rulesScreen.parentNode.removeChild(rulesScreen);
      }
      const canvas = document.getElementById('c');
      if (canvas) canvas.style.display = 'block';
      
      // Crear HUDs después de las reglas
      createLivesHUD();
      createAmmoHUD();
      createControlsHUD();
      createLightFogControlsHUD();
      createLevelHUD();
      createMinimap();
    }, 500);
  });
}
async function loadAllAssets() {
  await loadEnvironment();
  await Promise.all([createWeapon(), spawnAliens()]);
}
async function loadEnvironment() {
  try {
    const loader = new GLTFLoader();
    const envPath = validateAssetPath('./assets/models/BLD_Ghost_city.glb');
    const gltf = await loader.loadAsync(envPath);
    const environment = gltf.scene || gltf.scenes[0];
    if (environment) {
      environment.traverse((o) => {
        if (o.isMesh) { o.castShadow = true; o.receiveShadow = true; staticMeshes.push(o); }
      });
      scene.add(environment);
      worldOctree.fromGraphNode(environment);
      envBounds = new THREE.Box3().setFromObject(environment).expandByScalar(0.5);
      raycastTargets.push(...staticMeshes);
      updateLoadingProgress();
    }
  } catch (e) {
    console.warn('Sin ambiente, uso plano:', e);
    createFallbackEnvironment();
  }
}
function createFallbackEnvironment() {
  const floor = new THREE.Mesh(new THREE.BoxGeometry(200, 2, 200), new THREE.MeshLambertMaterial({ color: 0x228B22 }));
  floor.position.y = -1; floor.receiveShadow = true; scene.add(floor); staticMeshes.push(floor);
  worldOctree.fromGraphNode(floor);
  envBounds = new THREE.Box3(new THREE.Vector3(-100, -2, -100), new THREE.Vector3(100, 10, 100));
  raycastTargets.push(floor);
  updateLoadingProgress();
}

/* ========================= OBJETIVOS & ARMA ========================= */
function createTargets() {
  for (let i = 0; i < 5; i++) {
    const target = new THREE.Mesh(new THREE.BoxGeometry(2, 3, 0.2), new THREE.MeshPhongMaterial({ color: 0xFF0000 }));
    target.position.set((Math.random() - 0.5) * 40, 1.5, -10 - Math.random() * 20);
    target.castShadow = true; target.receiveShadow = true;
    scene.add(target); targetBoards.push(target);
  }
  raycastTargets.push(...targetBoards);
}

async function createWeapon() {
  weaponGroup = new THREE.Group();
  try {
    const loader = new GLTFLoader();
    const weaponPath = validateAssetPath('./assets/models/fps_ak-74m_animations.glb');
    const gltf = await loader.loadAsync(weaponPath);
    const pistolModel = gltf.scene || gltf.scenes[0];
    if (pistolModel) {
      pistolModel.traverse((o) => { if (o.isMesh) { o.castShadow = true; o.receiveShadow = true; } });
      pistolModel.scale.set(0.5, 0.5, 0.5);
      pistolModel.rotation.set(0, -Math.PI / 2, 0);
      weaponGroup.add(pistolModel);
    }
  } catch (e) {
    console.warn('Error loading weapon model, using fallback:', e);
    createFallbackWeapon();
  }
  createHands();
  weaponGroup.position.set(0.1, -0.25, -0.15);
  weaponGroup.rotation.set(-0.1, -Math.PI / 2, 0);
  weaponGroup.scale.set(1.2, 1.2, 1.2);
  weaponGroup.userData = {
    basePosition: weaponGroup.position.clone(),
    baseRotation: weaponGroup.rotation.clone(),
    sway: new THREE.Vector3(),
    bob: 0
  };
  camera.add(weaponGroup);
  updateLoadingProgress();
}
function createFallbackWeapon() {
  const gunMetal = new THREE.MeshPhongMaterial({ color: 0x1a1a1a, shininess: 30, specular: 0x333333 });
  const slide = new THREE.Mesh(new THREE.BoxGeometry(0.25, 0.08, 0.04), gunMetal);
  slide.castShadow = true; weaponGroup.add(slide);
  const barrel = new THREE.Mesh(new THREE.CylinderGeometry(0.008, 0.008, 0.15, 12), gunMetal);
  barrel.rotation.z = Math.PI / 2; barrel.position.set(0.18, 0.01, 0);
  barrel.castShadow = true; weaponGroup.add(barrel);
}
function createHands() {
  const skin = new THREE.MeshPhongMaterial({ color: 0xFFDBB3 });
  rightHand = new THREE.Group();
  const rightPalm = new THREE.Mesh(new THREE.BoxGeometry(0.06, 0.1, 0.03), skin);
  rightPalm.castShadow = true; rightHand.add(rightPalm);
  const thumb = new THREE.Mesh(new THREE.BoxGeometry(0.012, 0.04, 0.012), skin);
  thumb.position.set(0.035, 0.02, 0.02); thumb.rotation.set(0, 0, 0.5);
  thumb.castShadow = true; rightHand.add(thumb);
  for (let i = 0; i < 4; i++) {
    const finger = new THREE.Mesh(new THREE.BoxGeometry(0.01, 0.05, 0.01), skin);
    finger.position.set(-0.025 + i * 0.015, 0.055, -0.01); finger.castShadow = true; rightHand.add(finger);
  }
  rightHand.position.set(-0.05, -0.08, 0.02);
  rightHand.rotation.set(0.2, 0, 0.1);
  weaponGroup.add(rightHand);

  leftHand = new THREE.Group();
  const leftPalm = new THREE.Mesh(new THREE.BoxGeometry(0.06, 0.1, 0.03), skin);
  leftPalm.castShadow = true; leftHand.add(leftPalm);
  for (let i = 0; i < 4; i++) {
    const finger = new THREE.Mesh(new THREE.BoxGeometry(0.01, 0.05, 0.01), skin);
    finger.position.set(-0.025 + i * 0.015, 0.055, 0); finger.castShadow = true; leftHand.add(finger);
  }
  leftHand.position.set(-0.05, -0.08, -0.05);
  leftHand.rotation.set(0.2, 0, -0.2);
  weaponGroup.add(leftHand);
}

/* ========================= CONTROLES & MOVIMIENTO ========================= */
function onMouseDown(e) {
  if (document.pointerLockElement !== document.body) return;
  if (e.button === 0) shoot();
  if (keyStates['KeyR']) reload();
}
function onMouseMove(e) {
  if (document.pointerLockElement === document.body) {
    camera.rotation.y -= e.movementX / 800;
    camera.rotation.x -= e.movementY / 800;
  }
}
function getForwardVector() {
  camera.getWorldDirection(playerDirection);
  playerDirection.y = 0; playerDirection.normalize();
  return playerDirection;
}
function getSideVector() {
  camera.getWorldDirection(playerDirection);
  playerDirection.y = 0; playerDirection.normalize();
  playerDirection.cross(camera.up);
  return playerDirection;
}
function controls(dt) {
  const speedDelta = dt * (playerOnFloor ? 30 : 10);
  let moveVector = new THREE.Vector3();
  if (keyStates['KeyW']) moveVector.add(getForwardVector());
  if (keyStates['KeyS']) moveVector.add(getForwardVector().multiplyScalar(-1));
  if (keyStates['KeyA']) moveVector.add(getSideVector().multiplyScalar(-1));
  if (keyStates['KeyD']) moveVector.add(getSideVector());
  if (moveVector.length() > 0) { 
    moveVector.normalize().multiplyScalar(speedDelta); 
    playerVelocity.add(moveVector);
    if (playerOnFloor && Math.random() > 0.7) playSyntheticWalkSound();
  }
  if (playerOnFloor && keyStates['Space']) playerVelocity.y = 15;
  
  // Control de cámara con flechas
  const cameraSpeed = dt * 2;
  if (keyStates['ArrowLeft']) camera.rotation.y += cameraSpeed;
  if (keyStates['ArrowRight']) camera.rotation.y -= cameraSpeed;
  if (keyStates['ArrowUp']) camera.rotation.x += cameraSpeed;
  if (keyStates['ArrowDown']) camera.rotation.x -= cameraSpeed;
}
function playerCollisions() {
  const result = worldOctree.capsuleIntersect(playerCollider);
  playerOnFloor = false;
  if (result) {
    playerOnFloor = result.normal.y > 0;
    if (!playerOnFloor) playerVelocity.addScaledVector(result.normal, -result.normal.dot(playerVelocity));
    if (result.depth >= 1e-10) playerCollider.translate(result.normal.multiplyScalar(result.depth));
  }
  // Empuje contra aliens
  for (const alien of aliens) {
    const col = alien.userData.collider; if (!col) continue;
    const toPlayer = new THREE.Vector3().subVectors(playerCollider.start, col.start);
    const dist = toPlayer.length();
    if (dist < 1.2) {
      const pushDirection = toPlayer.normalize(); const pushDistance = 1.2 - dist;
      playerCollider.translate(pushDirection.multiplyScalar(pushDistance));
    }
  }
}
const _tmpDir = new THREE.Vector3();
const _tmpDelta = new THREE.Vector3();
let frameCounter = 0;
function updatePlayer(dt) {
  let damping = Math.exp(-4 * dt) - 1;
  if (!playerOnFloor) { playerVelocity.y -= GRAVITY * dt; damping *= 0.1; }
  playerVelocity.addScaledVector(playerVelocity, damping);
  const deltaPosition = _tmpDelta.copy(playerVelocity).multiplyScalar(dt);
  playerCollider.translate(deltaPosition);
  playerCollisions();
  camera.position.copy(playerCollider.end);
}

/* ========================= ALIENS & COMBATE ========================= */
function updateAliens(dt) {
  const playerPos = camera.position;
  const parity = frameCounter & 1;
  aliens.forEach((alien) => {
    if (!alien.userData.isPumpkin && (alien.userData.phase & 1) !== parity) return;
    const col = alien.userData.collider; const vel = alien.userData.velocity;
    if (!col || !vel) return;

    // MUERTO
    if (!alien.userData.isAlive) {
      // caída hasta suelo y hundimiento leve
      if (!alien.userData.onGround) {
        vel.y -= GRAVITY * dt; vel.x *= 0.95; vel.z *= 0.95;
        const deltaPosition = _tmpDelta.copy(vel).multiplyScalar(dt);
        col.translate(deltaPosition);
        const result = worldOctree.capsuleIntersect(col);
        if (result) {
          if (result.normal.y > 0) { vel.set(0,0,0); alien.userData.onGround = true; }
          if (result.depth >= 1e-10) col.translate(result.normal.multiplyScalar(result.depth));
        }
        alien.position.copy(col.start);
      }
      if (alien.userData.onGround && !alien.userData.corpseSettled) {
        alien.position.copy(col.start);
        alien.updateMatrixWorld(true);
        const box = new THREE.Box3().setFromObject(alien);
        const bottom = box.min.y; const yGround = groundYAt(alien.position.x, alien.position.z);
        const deltaY = yGround - bottom - CORPSE_SINK;
        alien.position.y += deltaY;
        vel.set(0,0,0); alien.userData.corpseSettled = true;
      }
      // Drop (una sola vez)
      if (!alien.userData.dropGiven) {
        alien.userData.dropGiven = true;
        if (alien.userData.isPumpkin) createPickup(alien.position, 'life');  // +1 vida
        else createPickup(alien.position, 'ammo'); // +10 balas
      }
      return;
    }

    // VIVO
    const alienPos = alien.position;
    const distance = alienPos.distanceTo(playerPos);
    if (!alien.userData.isApproaching && distance < APPROACH_IN) alien.userData.isApproaching = true;
    else if (alien.userData.isApproaching && distance > APPROACH_OUT) alien.userData.isApproaching = false;

    vel.y -= GRAVITY * dt;

    const idleAction = alien.userData.idleAction;
    const walkAction = alien.userData.walkAction;

    if (alien.userData.isApproaching) {
      if (alien.userData.isPumpkin) {
        vel.x = 0; vel.z = 0;
        if (walkAction) { walkAction.setEffectiveWeight(0); if (idleAction) idleAction.setEffectiveWeight(1); }
        alien.lookAt(playerPos.x, alien.position.y, playerPos.z);
        const now = Date.now();
        if (!alien.userData.lastAttackTime || now - alien.userData.lastAttackTime > 2000) {
          alien.userData.lastAttackTime = now;
          playAnimationFor(alien, 'Attack');
          shootBombAtPlayer(alien);
        }
      } else {
        if (walkAction) {
          alien.userData.walkWeight = Math.min(1, alien.userData.walkWeight + dt * 0.6);
          walkAction.setEffectiveWeight(alien.userData.walkWeight);
          if (idleAction) idleAction.setEffectiveWeight(1 - alien.userData.walkWeight);
        }
        if (distance > STOP_RANGE) {
          const dir = _tmpDir.subVectors(playerPos, alienPos).normalize(); dir.y = 0;
          const moveSpeed = ALIEN_WALK_SPEED;
          vel.x = dir.x * moveSpeed; vel.z = dir.z * moveSpeed;
          alien.lookAt(playerPos.x, alien.position.y, playerPos.z);
        } else {
          vel.x = 0; vel.z = 0;
          const now = Date.now();
          if (!alien.userData.lastAttackTime || now - alien.userData.lastAttackTime > 1200) {
            alien.userData.lastAttackTime = now;
            playAnimationFor(alien, 'Attack');
            // Daño cuerpo a cuerpo
            damagePlayer(1);
          }
        }
      }
    } else {
      if (alien.userData.isPumpkin) {
        vel.x = 0; vel.z = 0;
        if (walkAction) { walkAction.setEffectiveWeight(0); if (idleAction) idleAction.setEffectiveWeight(1); }
      } else {
        if (walkAction) {
          alien.userData.walkWeight = Math.max(0, alien.userData.walkWeight - dt * 0.6);
          walkAction.setEffectiveWeight(alien.userData.walkWeight);
          if (idleAction) idleAction.setEffectiveWeight(1 - alien.userData.walkWeight);
        }
        vel.x *= 0.85; vel.z *= 0.85;
      }
      const cur = alien.userData.currentAction;
      if (sharedClipCache.Attack && cur && cur.getClip() === sharedClipCache.Attack) {
        cur.stop(); alien.userData.currentAction = idleAction;
        if (idleAction) { idleAction.enabled = true; idleAction.play(); }
      }
    }

    // Física y colisiones
    const deltaPosition = _tmpDelta.copy(vel).multiplyScalar(dt);
    col.translate(deltaPosition);
    const result = worldOctree.capsuleIntersect(col);
    if (result) {
      const onFloor = result.normal.y > 0;
      if (!onFloor) vel.addScaledVector(result.normal, -result.normal.dot(vel));
      else vel.y = 0;
      if (result.depth >= 1e-10) col.translate(result.normal.multiplyScalar(result.depth));
    }
    alien.position.copy(col.start);
    alien.position.y -= 0.5;

    // Frenar empuje si muy cerca
    const alienToPlayer = _tmpDir.subVectors(playerCollider.start, col.start);
    if (alienToPlayer.length() < 2.5) {
      const moveDir = new THREE.Vector3(vel.x, 0, vel.z).normalize();
      const dirToPlayer = alienToPlayer.normalize();
      if (moveDir.dot(dirToPlayer) > 0) { vel.x = 0; vel.z = 0; }
    }
  });
}

/* ========================= HUD ========================= */
function createCrosshair() {
  const geo = new THREE.RingGeometry(0.008, 0.012, 8);
  const mat = new THREE.MeshBasicMaterial({ color: 0xFF0000, transparent: true, opacity: 0.8 });
  crosshair = new THREE.Mesh(geo, mat);
  crosshair.position.set(0, 0, -2);
  camera.add(crosshair);
}
function createLivesHUD() {
  const div = document.createElement('div');
  div.id = 'lives-hud';
  div.className = 'position-fixed';
  div.style.cssText = `
    top: 15px; left: 15px; z-index: 1000;
    background: linear-gradient(135deg, #ff4757, #ff3742);
    color: white; padding: 12px 18px; border-radius: 25px;
    font-family: 'Courier New', monospace; font-size: 16px; font-weight: bold;
    border: 3px solid rgba(255,255,255,0.3);
    box-shadow: 0 8px 32px rgba(255,71,87,0.4), inset 0 1px 0 rgba(255,255,255,0.2);
    backdrop-filter: blur(10px);
  `;
  div.innerHTML = `<i class="bi bi-heart-fill me-2" style="color: #ffff;"></i>VIDAS: ${playerLives}`;
  document.body.appendChild(div);
}
function updateLivesHUD() {
  const div = document.getElementById('lives-hud');
  if (div) div.innerHTML = `<i class="bi bi-heart-fill me-2" style="color: #fff;"></i>VIDAS: ${playerLives}`;
}
function createAmmoHUD() {
  const div = document.createElement('div');
  div.id = 'ammo-hud';
  div.className = 'position-fixed';
  div.style.cssText = `
    top: 15px; right: 15px; z-index: 1000;
    background: linear-gradient(135deg, #ffa502, #ff6348);
    color: white; padding: 12px 18px; border-radius: 25px;
    font-family: 'Courier New', monospace; font-size: 16px; font-weight: bold;
    border: 3px solid rgba(255,255,255,0.3);
    box-shadow: 0 8px 32px rgba(255,165,2,0.4), inset 0 1px 0 rgba(255,255,255,0.2);
    backdrop-filter: blur(10px);
  `;
  div.innerHTML = `<i class="bi bi-bullseye me-2" style="color: #fff;"></i>BALAS: ${ammoCount}`;
  document.body.appendChild(div);
}
function updateAmmoHUD() {
  const div = document.getElementById('ammo-hud');
  if (div) div.innerHTML = `<i class="bi bi-bullseye me-2" style="color: #fff;"></i>BALAS: ${ammoCount}`;
}
function createControlsHUD() {
  const box = document.createElement('div');
  box.id = 'controls-hud';
  box.className = 'position-fixed';
  box.style.cssText = `
    bottom: 15px; left: 15px; z-index: 1000;
    background: linear-gradient(145deg, #0a0a0a, #1a1a1a);
    color: #00ffff; padding: 18px 22px; border-radius: 12px;
    font-family: 'Orbitron', 'Courier New', monospace; font-size: 12px;
    border: 2px solid #00ffff; box-shadow: 0 0 20px rgba(0,255,255,0.4), inset 0 0 10px rgba(0,255,255,0.1);
    backdrop-filter: blur(20px); max-width: 300px;
    animation: glow 2s ease-in-out infinite alternate;
  `;
  box.innerHTML = `
    <style>
      @keyframes glow {
        from { box-shadow: 0 0 20px rgba(0,255,255,0.4), inset 0 0 10px rgba(0,255,255,0.1); }
        to { box-shadow: 0 0 30px rgba(0,255,255,0.6), inset 0 0 15px rgba(0,255,255,0.2); }
      }
    </style>
    <div style="margin-bottom: 10px; font-weight: bold; color: #00ffff; text-shadow: 0 0 10px #00ffff; font-size: 14px;">
      ⚡ GAME CONTROLS ⚡
    </div>
    <div style="line-height: 1.5; color: #ffffff; text-shadow: 0 0 5px rgba(255,255,255,0.5);">
      <div style="margin: 4px 0;">[⌘] WASD → MOVE • MOUSE → AIM</div>
      <div style="margin: 4px 0;">[🔥] CLICK → FIRE • R → RELOAD</div>
      <div style="margin: 4px 0;">[⬆️] SPACE → JUMP • ARROWS → CAM</div>
    </div>`;
  document.body.appendChild(box);
}

function createLightFogControlsHUD() {
  const box = document.createElement('div');
  box.id = 'lightfog-controls-hud';
  box.style.cssText = `
    position: fixed; left: 15px; bottom: 200px; z-index: 1000;
    background: linear-gradient(145deg, #1a0033, #050505ff);
    color: #ff00ff; padding: 14px 18px; border-radius: 10px;
    font-family: 'Orbitron', 'Courier New', monospace; font-size: 11px;
    border: 2px solid #ff00ff; box-shadow: 0 0 15px rgba(57, 144, 226, 0.5), inset 0 0 8px rgba(255,0,255,0.1);
    backdrop-filter: blur(15px); max-width: 220px;
    animation: pulse 3s ease-in-out infinite;
  `;
  box.innerHTML = `
    <style>
      @keyframes pulse {
        0%, 100% { border-color: #271f27ff; }
        50% { border-color: #12819cff; }
      }
    </style>
    <div style="font-weight: bold; margin-bottom: 8px; color: #7555e6ff; text-shadow: 0 0 8px #6b656bff; font-size: 12px;">
      ⚙️ ADVANCED SETTINGS
    </div>
    <div style="line-height: 1.4; color: #ffffff; text-shadow: 0 0 3px rgba(255,255,255,0.3);">
      <div>[💡] Q/E → LIGHT POWER</div>
      <div>[🎨] T → LIGHT COLOR</div>
      <div>[🌫️] F/G → FOG NEAR</div>
      <div>[🌌] H/J → FOG FAR</div>
      <div>[🌅] N → DAY/NIGHT</div>
      <div>[🚀] B → TELEPORT</div>
    </div>`;
  document.body.appendChild(box);
}

function createLevelHUD() {
  levelHUD = document.createElement('div');
  levelHUD.id = 'levelHUD';
  levelHUD.className = 'position-fixed d-flex align-items-center';
  levelHUD.style.cssText = `
    top: 10px; left: 50%; transform: translateX(-50%);
    z-index: 1000; background: rgba(0,0,0,0.8);
    color: #00ff00; padding: 8px 15px;
    border-radius: 20px; font-family: 'Courier New', monospace;
    font-size: 14px; font-weight: bold;
    border: 2px solid #00ff00; box-shadow: 0 0 10px rgba(0,255,0,0.3);
  `;
  document.body.appendChild(levelHUD);
  updateLevelHUD();
}

function updateLevelHUD() {
  if (!levelHUD) return;
  const config = LEVEL_CONFIG[currentLevel];
  const remaining = config.aliensToKill - aliensKilled;
  levelHUD.innerHTML = `
    <i class="bi bi-trophy-fill me-2"></i>
    NIVEL ${currentLevel} | ALIENS: ${remaining} restantes
  `;
}

function updateLighting() {
  if (directionalLight) {
    directionalLight.intensity = lightControls.intensity;
    directionalLight.color.setHex(lightControls.color);
    directionalLight.position.set(lightControls.posX, lightControls.posY, lightControls.posZ);
  }
}

function updateFog() {
  if (scene.fog) {
    scene.fog.near = fogControls.near;
    scene.fog.far = fogControls.far;
    scene.fog.color.setHex(fogControls.color);
  }
}

function updateSky() {
  const skyColor = skyControls.isDay ? skyControls.dayColor : skyControls.nightColor;
  scene.background.setHex(skyColor);
}

function applyLevelEnvironment() {
  const config = LEVEL_CONFIG[currentLevel];
  
  if (config.environment === 'night') {
    // Nivel 2: Noche
    skyControls.isDay = false;
    lightControls.intensity = 0.6;
    lightControls.color = 0x4444ff;
    scene.background.setHex(0x000011);
    scene.fog.color.setHex(0x000011);
    ambientLight.intensity = 0.3;
  } else if (config.environment === 'fog') {
    // Nivel 3: Mucha niebla
    skyControls.isDay = false;
    lightControls.intensity = 0.4;
    lightControls.color = 0x888888;
    scene.background.setHex(0x333333);
    scene.fog.near = 10;
    scene.fog.far = 50;
    scene.fog.color.setHex(0x666666);
    ambientLight.intensity = 0.2;
  } else {
    // Nivel 1: Día normal
    skyControls.isDay = true;
    lightControls.intensity = 1.4;
    lightControls.color = 0xffffff;
    scene.background.setHex(0x87CEEB);
    scene.fog.near = 50;
    scene.fog.far = 200;
    scene.fog.color.setHex(0x87CEEB);
    ambientLight.intensity = 0.8;
  }
  
  updateLighting();
  updateFog();
  updateSky();
}

function checkLevelProgression() {
  const config = LEVEL_CONFIG[currentLevel];
  if (aliensKilled >= config.aliensToKill) {
    if (currentLevel < 3) {
      currentLevel++;
      aliensKilled = 0;
      updateLevelHUD();
      applyLevelEnvironment();
      
      // Spawn más aliens para el nuevo nivel
      setTimeout(() => {
        spawnLevelAliens();
      }, 2000);
      
      // Mostrar mensaje de nivel completado
      showLevelComplete();
    } else {
      // Juego completado
      showGameComplete();
    }
  }
}

function spawnLevelAliens() {
  const config = LEVEL_CONFIG[currentLevel];
  const spawnCount = Math.min(config.maxAliens, config.aliensToKill - aliensKilled);
  
  for (let i = 0; i < spawnCount; i++) {
    const spawnPoint = SPAWN_POINTS[Math.floor(Math.random() * SPAWN_POINTS.length)];
    if (Math.random() > 0.7) {
      spawnPumpkinAlienAt(spawnPoint, i);
    } else {
      spawnAlienAt(spawnPoint, false, i);
    }
  }
}

function showLevelComplete() {
  const overlay = document.createElement('div');
  overlay.style.cssText = `
    position: fixed; top: 50%; left: 50%; transform: translate(-50%, -50%);
    background: rgba(0,0,0,0.9); color: #00ff00; padding: 20px 40px;
    border-radius: 15px; font-family: 'Courier New', monospace;
    font-size: 24px; font-weight: bold; z-index: 1500;
    border: 3px solid #00ff00; box-shadow: 0 0 20px rgba(0,255,0,0.5);
    text-align: center;
  `;
  overlay.innerHTML = `
    <div>¡NIVEL ${currentLevel - 1} COMPLETADO!</div>
    <div style="font-size: 16px; margin-top: 10px; opacity: 0.8;">Avanzando al Nivel ${currentLevel}...</div>
  `;
  document.body.appendChild(overlay);
  
  setTimeout(() => {
    if (overlay.parentNode) overlay.parentNode.removeChild(overlay);
  }, 3000);
}

function showGameComplete() {
  gameOver = true;
  const overlay = document.createElement('div');
  overlay.style.cssText = `
    position: fixed; top: 0; left: 0; width: 100%; height: 100%;
    background: rgba(0,0,0,0.9); color: #00ff00; display: flex;
    flex-direction: column; align-items: center; justify-content: center;
    font-family: 'Courier New', monospace; z-index: 1500;
  `;
  overlay.innerHTML = `
    <h1 style="font-size: 48px; margin-bottom: 20px; text-shadow: 0 0 30px #00ff00;">¡FELICIDADES!</h1>
    <p style="font-size: 24px; margin-bottom: 10px;">Has completado todos los niveles</p>
    <p style="font-size: 18px; opacity: 0.8; margin-bottom: 30px;">Aliens eliminados: ${aliensKilled}</p>
    <button id="btn-restart-complete" style="padding: 15px 30px; font-size: 18px; border: none; border-radius: 10px; cursor: pointer; background: #00ff00; color: #000; font-weight: bold;">Jugar de Nuevo</button>
  `;
  document.body.appendChild(overlay);
  document.getElementById('btn-restart-complete').addEventListener('click', () => {
    playSyntheticMenuSound();
    currentLevel = 1;
    aliensKilled = 0;
    restartGame();
  });
}

/* ========================= DISPARO & RELOAD ========================= */
function createBullet(startPos, direction) {
  const bullet = new THREE.Mesh(
    new THREE.SphereGeometry(0.02, 8, 8),
    new THREE.MeshBasicMaterial({ color: 0xFFD700 })
  );
  bullet.position.copy(startPos);
  bullet.velocity = direction.clone().multiplyScalar(50);
  bullet.life = 2.0;
  bullet.userData.isBomb = false;
  scene.add(bullet); bullets.push(bullet);
}
function shoot() {
  if (isReloading || gameOver) return;
  if (ammoCount <= 0) { playSfx('empty', 0.5); return; }
  ammoCount--; updateAmmoHUD(); playSfx('shoot', 0.45, 1 + Math.random()*0.05); playSyntheticShootSound();
  
  // Verificar game over por falta de munición
  if (ammoCount <= 0) {
    checkAmmoGameOver();
  }

  const originalPos = weaponGroup.position.clone();
  const originalRot = weaponGroup.rotation.clone();
  weaponGroup.position.z += 0.03; weaponGroup.rotation.x -= 0.08;

  const muzzleFlash = new THREE.Mesh(
    new THREE.SphereGeometry(0.015, 8, 8),
    new THREE.MeshBasicMaterial({ color: 0xFFAA00, transparent: true, opacity: 0.9 })
  );
  muzzleFlash.position.set(0.25, 0.01, 0); weaponGroup.add(muzzleFlash);

  const bulletStart = new THREE.Vector3();
  camera.getWorldPosition(bulletStart);
  bulletStart.add(new THREE.Vector3(0, -0.1, 0));
  const bulletDir = new THREE.Vector3(0, 0, -1);
  camera.getWorldDirection(bulletDir);
  createBullet(bulletStart, bulletDir);

  setTimeout(() => {
    weaponGroup.position.copy(originalPos);
    weaponGroup.rotation.copy(originalRot);
    weaponGroup.remove(muzzleFlash);
  }, 80);
}
function reload() {
  if (isReloading || gameOver) return;
  isReloading = true; playSfx('reload', 0.35); playSyntheticReloadSound();
  leftHand.position.set(-0.05, -0.15, -0.1);
  leftHand.rotation.set(-0.5, 0.3, -0.2);
  setTimeout(() => {
    leftHand.position.set(-0.05, -0.08, -0.05);
    leftHand.rotation.set(0.2, 0, -0.2);
    isReloading = false;
  }, 1200);
}

/* ========================= BOMBAS & BALAS ========================= */
const bulletRay = new THREE.Raycaster();
const bulletRayDir = new THREE.Vector3();

function shootBombAtPlayer(alien) {
  if (!alien.userData.isAlive) return;
  let spawnPos = alien.position.clone(); spawnPos.y += 1.5;
  let rightArm = null;
  alien.traverse((child) => {
    const n = child.name ? child.name.toLowerCase() : '';
    if (n.includes('rightarm') || n.includes('right_arm') || n.includes('arm_r') || n.includes('hand_r') || n.includes('r_hand')) rightArm = child;
  });
  if (rightArm) rightArm.getWorldPosition(spawnPos);
  const playerPos = camera.position.clone();
  const dir = new THREE.Vector3().subVectors(playerPos, spawnPos).normalize();
  spawnPos.add(dir.clone().multiplyScalar(0.8));
  const bomb = new THREE.Mesh(new THREE.SphereGeometry(0.15, 8, 8), new THREE.MeshBasicMaterial({ color: 0xFF4400 }));
  bomb.position.copy(spawnPos);
  bomb.velocity = dir.clone().multiplyScalar(15); bomb.velocity.y += 3;
  bomb.life = 5.0;
  bomb.userData.isBomb = true;
  bomb.userData.owner = alien;
  bomb.userData.arming = 0.15;
  scene.add(bomb); bullets.push(bomb);
}

function updateBullets(dt) {
  for (let i = bullets.length - 1; i >= 0; i--) {
    const b = bullets[i];
    // movimiento
    b.position.addScaledVector(b.velocity, dt);
    if (b.userData && b.userData.isBomb) b.velocity.y -= 9.8 * dt;
    b.life -= dt;
    if (b.userData && b.userData.isBomb && b.userData.arming > 0) b.userData.arming -= dt;

    // daño por proximidad de bomba al jugador
    if (b.userData && b.userData.isBomb) {
      const dToPlayer = b.position.distanceTo(camera.position);
      if (dToPlayer < 1.1) {
        // explosión y daño
        playSfx('explosion', 0.6);
        damagePlayer(1);
        scene.remove(b); bullets.splice(i, 1);
        continue;
      }
    }

    // Raycast hacia delante
    bulletRayDir.copy(b.velocity).normalize();
    bulletRay.set(b.position, bulletRayDir);
    let hits = raycastTargets.length ? bulletRay.intersectObjects(raycastTargets, true) : [];

    if (b.userData && b.userData.isBomb && b.userData.owner && b.userData.owner.userData.hitMeshes) {
      const ignore = b.userData.owner.userData.hitMeshes;
      hits = hits.filter((h) => !ignore.includes(h.object));
    }

    const distThreshold = b.userData && b.userData.isBomb ? 0.05 : 0.2;
    const canCollide = !(b.userData && b.userData.isBomb && b.userData.arming > 0);

    if (canCollide && hits.length > 0 && hits[0].distance < distThreshold) {
      const hit = hits[0];

      if (b.userData && b.userData.isBomb) {
        playSfx('explosion', 0.5);
        scene.remove(b); bullets.splice(i, 1);
        continue;
      }

      // Bala del jugador golpea alien
      if (hit.object.userData && hit.object.userData.isAlien) {
        let alien = hit.object;
        while (alien.parent && !aliens.includes(alien)) alien = alien.parent;
        if (alien && aliens.includes(alien) && alien.userData.isAlive) {
          alien.userData.hitCount = (alien.userData.hitCount || 0) + 1;
          alien.userData.health--;
          if (alien.userData.hitCount < 3 && alien.userData.health > 0) {
            const jitter = 40 + Math.random() * 120;
            setTimeout(() => { if (alien.userData.isAlive) playAnimationFor(alien, 'React'); }, jitter);
            setTimeout(() => { if (alien.userData.isAlive) playBaseFor(alien); }, jitter + 650 + Math.random() * 200);
          } else {
            // Muere
            if (alien.userData.isAlive) {
              playSfx('alien_death', 0.45);
              alien.userData.isAlive = false; alien.userData.isAttacking = false;
              playAnimationFor(alien, 'Death');
              aliensKilled++;
              updateLevelHUD();
              checkLevelProgression();
            }
          }
        }
      }

      scene.remove(b); bullets.splice(i, 1);
    } else if (b.life <= 0 || (b.userData && b.userData.isBomb && b.position.y <= 0)) {
      scene.remove(b); bullets.splice(i, 1);
    }
  }
}

/* ========================= PICKUPS ========================= */
function createPickup(position, type /* 'life' | 'ammo' */) {
  const isLife = type === 'life';
  
  // Crear grupo para el pickup con efectos
  const pickupGroup = new THREE.Group();
  
  // Mesh principal
  const mat = new THREE.MeshPhongMaterial({ 
    color: isLife ? 0x00ff88 : 0x00aaff, 
    emissive: isLife ? 0x004422 : 0x002244, 
    emissiveIntensity: 0.8,
    transparent: true,
    opacity: 0.9
  });
  const geo = isLife
    ? new THREE.IcosahedronGeometry(0.2, 1)
    : new THREE.BoxGeometry(0.35, 0.25, 0.25);
  const mesh = new THREE.Mesh(geo, mat);
  
  // Anillo de luz exterior
  const ringGeo = new THREE.RingGeometry(0.3, 0.35, 16);
  const ringMat = new THREE.MeshBasicMaterial({ 
    color: isLife ? 0x00ff88 : 0x00aaff,
    transparent: true,
    opacity: 0.6,
    side: THREE.DoubleSide
  });
  const ring = new THREE.Mesh(ringGeo, ringMat);
  ring.rotation.x = -Math.PI / 2;
  
  pickupGroup.add(mesh);
  pickupGroup.add(ring);
  
  mesh.castShadow = true; mesh.receiveShadow = true;
  const yGround = groundYAt(position.x, position.z);
  pickupGroup.position.set(position.x, yGround + 0.6, position.z);
  pickupGroup.userData.isPickup = true; pickupGroup.userData.pickType = type;
  scene.add(pickupGroup);
  pickups.push({ mesh: pickupGroup, type, rot: 0, bob: 0, groundY: yGround });
}

function updatePickups(dt) {
  for (let i = pickups.length - 1; i >= 0; i--) {
    const p = pickups[i];
    p.rot += dt * 2; p.bob += dt * 2;
    p.mesh.rotation.y = p.rot;
    p.mesh.position.y = p.groundY + 0.6 + Math.sin(p.bob) * 0.08;

    // recolecta si está cerca
    const d = p.mesh.position.distanceTo(playerCollider.start);
    if (d < 1.5) {
      if (p.type === 'life') {
        playerLives += 1; updateLivesHUD();
      } else {
        ammoCount += 10; updateAmmoHUD();
      }
      playSfx('pickup', 0.6);
      scene.remove(p.mesh);
      pickups.splice(i, 1);
    }
  }
}

/* ========================= VIDA & GAME OVER ========================= */
function damagePlayer(amount = 1) {
  const now = Date.now();
  if (now - lastDamageTime < 700 || gameOver) return;
  lastDamageTime = now;
  playerLives -= amount;
  if (playerLives < 0) playerLives = 0;
  updateLivesHUD();
  playSfx('hit', 0.5);

  // feedback visual breve
  flashDamage();

  if (playerLives <= 0) {
    onGameOver();
  }
}
function flashDamage() {
  const overlay = document.createElement('div');
  overlay.style.position = 'fixed'; overlay.style.left = 0; overlay.style.top = 0;
  overlay.style.width = '100%'; overlay.style.height = '100%';
  overlay.style.background = 'rgba(255,0,0,0.25)'; overlay.style.pointerEvents = 'none';
  overlay.style.zIndex = '1200';
  document.body.appendChild(overlay);
  setTimeout(() => { try { overlay.parentNode.removeChild(overlay); } catch {} }, 120);
}
function onGameOver(reason = 'vidas') {
  gameOver = true;
  playSfx('gameover', 0.7);
  try { document.exitPointerLock(); } catch {}
  const ov = document.createElement('div');
  ov.id = 'game-over-overlay';
  ov.style.position = 'fixed';
  ov.style.inset = '0';
  ov.style.background = 'rgba(0,0,0,0.8)';
  ov.style.display = 'flex';
  ov.style.flexDirection = 'column';
  ov.style.alignItems = 'center';
  ov.style.justifyContent = 'center';
  ov.style.color = '#fff';
  ov.style.fontFamily = 'Arial, sans-serif';
  ov.style.zIndex = '1500';
  const message = reason === 'balas' ? 'Te has quedado sin munición.' : 'Has perdido todas tus vidas.';
  ov.innerHTML = `
    <h2 style="font-size: 36px; margin: 0 0 16px 0;">¡Game Over!</h2>
    <p style="opacity: 0.85; margin: 0 0 24px 0;">${message}</p>
    <button id="btn-restart" style="padding: 10px 16px; font-size: 16px; border: none; border-radius: 8px; cursor: pointer; background: #1e90ff; color: white;">Reiniciar</button>
  `;
  document.body.appendChild(ov);
  document.getElementById('btn-restart').addEventListener('click', () => {
    playSyntheticMenuSound();
    restartGame();
  });
}

function checkAmmoGameOver() {
  const hasAmmoPickups = pickups.some(p => p.type === 'ammo');
  const hasLiveAliens = aliens.some(a => a.userData.isAlive);
  if (ammoCount <= 0 && !hasAmmoPickups && hasLiveAliens) {
    onGameOver('balas');
  }
}

/* ========================= RESIZE ========================= */
function onResize() {
  renderer.setSize(window.innerWidth, window.innerHeight);
  camera.aspect = window.innerWidth / window.innerHeight;
  camera.updateProjectionMatrix();
}

/* ========================= LOOP ========================= */
let fpsTimer = 0, frameCountForFPS = 0, fps = 60;
let currentDPR = Math.min(window.devicePixelRatio || 1, 1.0);
let mixerSkip = false;
const FPS_UPDATE_INTERVAL = 1.0;
const MIN_FPS_THRESHOLD = 45;
const MAX_FPS_THRESHOLD = 70;
const MIN_DPR = 0.75;
const MAX_DPR = 1.25;

function animate() {
  requestAnimationFrame(animate);
  const dt = Math.min(0.05, clock.getDelta());

  if (!mixerSkip && mixers.length > 0) {
    for (let i = 0; i < mixers.length; i++) { try { mixers[i].update(dt); } catch {} }
  }
  mixerSkip = !mixerSkip;

  try {
    controls(dt);
    updatePlayer(dt);
    updateAliens(dt);
    teleportPlayerIfOob();
    updateBullets(dt);
    updatePickups(dt);
    updateLivesHUD(); // por si se modifica en daños/pickups

    miniAccum += dt;
    if (miniAccum > 0.12) { updateMinimap(); miniAccum = 0; }

    updatePerformanceMetrics(dt);

    frameCounter++;
    renderer.render(scene, camera);
  } catch (error) {
    console.error('Error in animation loop:', error);
  }
}
function updatePerformanceMetrics(dt) {
  frameCountForFPS++; fpsTimer += dt;
  if (fpsTimer >= FPS_UPDATE_INTERVAL) {
    fps = frameCountForFPS / fpsTimer; frameCountForFPS = 0; fpsTimer = 0;
    if (fps < MIN_FPS_THRESHOLD && currentDPR > MIN_DPR) {
      currentDPR = Math.max(MIN_DPR, currentDPR - 0.1); renderer.setPixelRatio(currentDPR); onResize();
    } else if (fps > MAX_FPS_THRESHOLD && currentDPR < MAX_DPR) {
      currentDPR = Math.min(MAX_DPR, currentDPR + 0.05); renderer.setPixelRatio(currentDPR); onResize();
    }
  }
}
function checkAlienCollisions() {/* no-op */}
function teleportPlayerIfOob() {
  if (camera.position.y <= -25) {
    const rooftopY = 25;
    const rooftopX = 25;
    const rooftopZ = 58;
    playerCollider.start.set(rooftopX, rooftopY + 0.35, rooftopZ);
    playerCollider.end.set(rooftopX, rooftopY + 1.0, rooftopZ);
    camera.position.copy(playerCollider.end);
    camera.rotation.set(0, 0, 0);
  }
}

/* ========================= HUD AMMO/LIFE YA CREADOS ARRIBA ========================= */

/* ========================= REINICIO ========================= */
async function restartGame() {
  const over = document.getElementById('game-over-overlay');
  if (over && over.parentNode) over.parentNode.removeChild(over);

  // Reset contadores de loading
  loadedAssets = 0;
  totalAssets = TOTAL_ASSETS + 9;
  
  // Ocultar canvas y mostrar loading
  const canvas = document.getElementById('c');
  if (canvas) canvas.style.display = 'none';
  
  loadingScreen = document.createElement('div');
  loadingScreen.style.cssText = `
    position: fixed; top: 0; left: 0; width: 100%; height: 100%;
    background: #000; color: #fff; display: flex; flex-direction: column;
    justify-content: center; align-items: center; z-index: 1000;
    font-family: 'Arial', sans-serif;`;
  loadingScreen.innerHTML = `
    <h1 style="font-size: 3em; margin-bottom: 20px; text-shadow: 0 0 20px #00ff00;">ALIEN HUNTER</h1>
    <p style="font-size: 1.2em; margin-bottom: 30px;">Reiniciando...</p>`;
  document.body.appendChild(loadingScreen);

  // limpiar bullets
  for (const b of bullets) { try { scene.remove(b); } catch {} }
  bullets = [];

  // limpiar pickups
  for (const p of pickups) { try { scene.remove(p.mesh); } catch {} }
  pickups.length = 0;

  // limpiar aliens y raycast targets asociados
  for (const a of aliens) {
    try {
      if (a.userData?.hitMeshes?.length) {
        for (const m of a.userData.hitMeshes) {
          const i1 = raycastTargets.indexOf(m); if (i1 !== -1) raycastTargets.splice(i1, 1);
          const i2 = alienHitMeshes.indexOf(m); if (i2 !== -1) alienHitMeshes.splice(i2, 1);
        }
      }
      scene.remove(a);
    } catch {}
  }
  aliens = [];
  mixers = [];

  // reset jugador y nivel
  playerLives = INITIAL_LIVES; ammoCount = INITIAL_AMMO;
  lastDamageTime = 0; gameOver = false;
  currentLevel = 1; aliensKilled = 0;
  updateLivesHUD(); updateAmmoHUD(); updateLevelHUD();
  
  // Limpiar spawner anterior
  if (alienSpawner) {
    clearInterval(alienSpawner);
    alienSpawner = null;
  }

  playerVelocity.set(0,0,0);
  for (const k in keyStates) delete keyStates[k];

  await spawnAliens();
  setPlayerStartSafeFromAliens(14);
  applyLevelEnvironment();
  
  // Esperar 8 segundos antes de ocultar loading
  setTimeout(() => {
    hideLoadingScreen();
  }, 8000);
}

/* Fin del archivo */
