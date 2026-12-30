import Gln.GaussianModel.RationalPoints.Elliptic.Defs

noncomputable section
namespace GaussianFoundations.Points.Pencils
variable {k : Type} [Field k] {X ι κ α D D' D'' : Type} [Variety k X] [AddCommGroup D] [Module (X → k) D] [AddCommGroup D'] [Module (X → k) D']
  [AddCommGroup D''] [Module (X → k) D'']

variable (X D) in
structure Mod where
  (N Z : (Idx X →₀ ℕ) → AddSubgroup D)
  smulN {d e g v} : IsForm e g → v ∈ N (d + e) → g • v ∈ N d
  smulZ {d e g v} : IsForm e g → v ∈ Z (d + e) → g • v ∈ Z d

theorem as {N : (Idx X →₀ ℕ) → AddSubgroup D} {d d' v v'} (h : v ∈ N d) (e : d = d' := by module) (e' : v = v' := by module) : v' ∈ N d' := e ▸ e' ▸ h

namespace Mod
variable (F : Mod X D) {d' e e' e₁ e₂ : Idx X →₀ ℕ} {g s s' t : X → k}

theorem mulN (h : IsForm e g) {v} (m : v ∈ F.N d') (d) (q : d' = d + e := by module) : g • v ∈ F.N d := F.smulN h (q ▸ m)
theorem mulZ (h : IsForm e g) {v} (m : v ∈ F.Z d') (d) (q : d' = d + e := by module) : g • v ∈ F.Z d := F.smulZ h (q ▸ m)

structure Square (s t : X → k) (e e' : Idx X →₀ ℕ) : Prop where
  hs : IsForm e s
  ht : IsForm e' t
  left (d) {u} : u ∈ F.N (d + e + e') → s • u ∈ F.Z (d + e') → t • u ∈ F.Z (d + e) → u ∈ F.Z (d + e + e')
  middle (d) {a b} : a ∈ F.N (d + e') → b ∈ F.N (d + e) → t • a - s • b ∈ F.Z d →
    ∃ u ∈ F.N (d + e + e'), a - s • u ∈ F.Z (d + e') ∧ b - t • u ∈ F.Z (d + e)
  right (d) {v} : v ∈ F.N d → ∃ a ∈ F.N (d + e'), ∃ b ∈ F.N (d + e), v - (t • a - s • b) ∈ F.Z d

def pi (ι : Type) : Mod X (ι → D) where
  N d := .pi .univ fun _ => F.N d
  Z d := .pi .univ fun _ => F.Z d
  smulN h m i _ := F.smulN h (m i trivial)
  smulZ h m i _ := F.smulZ h (m i trivial)

@[simp] theorem mem_pi_N_iff {d v} : v ∈ (F.pi ι).N d ↔ ∀ i, v i ∈ F.N d := by simp [pi, AddSubgroup.mem_pi]
@[simp] theorem mem_pi_Z_iff {d v} : v ∈ (F.pi ι).Z d ↔ ∀ i, v i ∈ F.Z d := by simp [pi, AddSubgroup.mem_pi]

structure Maps (F' : Mod X D') (A : D →ₗ[X → k] D') (e : Idx X →₀ ℕ) : Prop where
  N (d) {v} : v ∈ F.N (d + e) → A v ∈ F'.N d
  Z (d) {v} : v ∈ F.Z (d + e) → A v ∈ F'.Z d

variable {F} {F' : Mod X D'}

def coker (F : Mod X D) (F' : Mod X D') (A : D →ₗ[X → k] D') (e : Idx X →₀ ℕ) : Mod X D' where
  N := F'.N
  Z d := { carrier := {v | ∃ u ∈ F.N (d + e), v - A u ∈ F'.Z d}
           zero_mem' := ⟨0, by simp⟩
           add_mem' := fun ⟨u, h, z⟩ ⟨u', h', z'⟩ => ⟨u + u', add_mem h h', by rw [map_add]; exact as (add_mem z z')⟩
           neg_mem' := fun ⟨u, h, z⟩ => ⟨-u, neg_mem h, by rw [map_neg]; exact as (neg_mem z)⟩ }
  smulN := F'.smulN
  smulZ {d _ g _} h := fun ⟨u, m, z⟩ => ⟨g • u, F.mulN h m _, by rw [map_smul]; exact as (F'.smulZ h z)⟩

namespace Square

theorem symm (h : F.Square s t e e') : F.Square t s e' e where
  hs := h.ht
  ht := h.hs
  left d _ m a b := as (h.left d (as m) b a)
  middle d _ _ ha hb z := let ⟨u, m, p, q⟩ := h.middle d hb ha (as (neg_mem z)); ⟨u, as m, q, p⟩
  right d _ m := let ⟨a, ha, b, hb, z⟩ := h.right d m; ⟨-b, neg_mem hb, -a, neg_mem ha, as z⟩

theorem mul (h : F.Square s t e₁ e') (h' : F.Square s' t e₂ e') : F.Square (s * s') t (e₁ + e₂) e' where
  hs := h.hs.mul h'.hs
  ht := h.ht
  left d u m a b := by
    have := h.left d (F.mulN h'.hs m _) (as a) (as (F.mulZ h'.hs b (d + e₁)))
    exact as (h'.left (d + e₁) (as m) this (as b))
  middle d a b ha hb z := by
    obtain ⟨v, hv, p, q⟩ := h.middle d ha (F.mulN h'.hs hb _) (as z)
    obtain ⟨u, hu, p', q'⟩ := h'.middle (d + e₁) (b := b) hv (as hb) (as (neg_mem q))
    exact ⟨u, as hu, as (add_mem p (F.mulZ h.hs p' _)), as q'⟩
  right d v m := by
    obtain ⟨a, ha, b, hb, z⟩ := h.right d m
    obtain ⟨a', ha', b', hb', z'⟩ := h'.right _ hb
    exact ⟨a - s • a', sub_mem ha (F.mulN h.hs ha' _), -b', as (neg_mem hb'), as (sub_mem z (F.smulZ h.hs z'))⟩

theorem pow_left (h : F.Square s t e e') (r : ℕ) : F.Square (s ^ r) t (r • e) e' := by
  induction r with
  | succ r i => rw [pow_succ, succ_nsmul]; exact i.mul h
  | zero =>
    rw [pow_zero, zero_smul]
    exact ⟨.const 1, h.ht, fun d _ _ a _ => as a, fun d a b ha _ z => ⟨a, as ha, by simp, as (neg_mem z)⟩,
      fun d v m => ⟨0, zero_mem _, -v, as (neg_mem m), by simp⟩⟩

theorem pow (h : F.Square s t e e') (r : ℕ) : F.Square (s ^ r) (t ^ r) (r • e) (r • e') := ((h.pow_left r).symm.pow_left r).symm

protected theorem pi (h : F.Square s t e e') (ι) : (F.pi ι).Square s t e e' := by
  refine ⟨h.hs, h.ht, ?_, ?_, ?_⟩ <;> simp only [mem_pi_N_iff, mem_pi_Z_iff]
  · exact fun d _ m a b i => h.left d (m i) (a i) (b i)
  · intro d a b ha hb z
    choose u h using fun i => h.middle d (ha i) (hb i) (z i)
    exact ⟨u, by simp [h]⟩
  · intro d v m
    choose a ha b hb z using fun i => h.right d (m i)
    exact ⟨a, ha, b, hb, z⟩

protected theorem coker {A ε} (h : F.Square s t e e') (h' : F'.Square s t e e') (m : F.Maps F' A ε)
    (i : ∀ d u, u ∈ F.N (d + ε) → A u ∈ F'.Z d → u ∈ F.Z (d + ε)) : (F.coker F' A ε).Square s t e e' where
  hs := h.hs
  ht := h.ht
  left d w hw := by
    rintro ⟨a, ha, p⟩ ⟨b, hb, q⟩
    obtain ⟨u, hu, p', q'⟩ := h.middle (d + ε) (a := a) (b := b) (as ha) (as hb) <| i _ _ (sub_mem (F.mulN h.ht ha _) (F.mulN h.hs hb _)) <| by
      simp only [map_sub, map_smul]; exact as (sub_mem (F'.smulZ h.hs q) (F'.smulZ h.ht p))
    have p' := m.Z (d + e') (as p' (e' := rfl))
    have q' := m.Z (d + e) (as q' (e' := rfl))
    simp only [map_sub, map_smul] at p' q'
    exact ⟨u, as hu, h'.left d (sub_mem hw (m.N _ (as hu))) (as (add_mem p p')) (as (add_mem q q'))⟩
  middle d a b ha hb := by
    rintro ⟨u, hu, z⟩
    obtain ⟨a', ha', b', hb', z'⟩ := h.right _ hu
    have z' := m.Z d z'
    simp only [map_sub, map_smul] at z'
    obtain ⟨w, hw, p, q⟩ := h'.middle d (sub_mem ha (m.N _ (v := a') (as ha'))) (sub_mem hb (m.N _ (v := b') (as hb'))) (as (add_mem z z'))
    exact ⟨w, hw, ⟨a', as ha', as p⟩, b', as hb', as q⟩
  right d _ m := let ⟨a, ha, b, hb, z⟩ := h'.right d m; ⟨a, ha, b, hb, 0, by simpa⟩

end Square

theorem step {F'' : Mod X D''} {A : D' →ₗ[X → k] D} {A' : D'' →ₗ[X → k] D'} {a a' c d} (hg : IsForm c g) (q : F.Square s t e e) (q' : F'.Square s t e e)
    (q'' : F''.Square s t e e) (m : F'.Maps F A a) (m' : F''.Maps F' A' a') (z : ∀ w, A (A' w) = 0)
    (kill : ∀ w ∈ F'.N (d + 2 • e + c + a), A w ∈ F.Z (d + 2 • e + c) → (g * s) • w ∈ (F''.coker F' A' a').Z (d + e + a))
    {v} (hv : v ∈ F.N (d + 4 • e + 2 • c)) (h₁ : (g * s) • v ∈ (F'.coker F A a).Z (d + 3 • e + c))
    (h₂ : (g * t) • v ∈ (F'.coker F A a).Z (d + 3 • e + c)) : (g * g) • v ∈ (F'.coker F A a).Z (d + 4 • e) := by
  obtain ⟨x, hx, p₁⟩ := h₁
  obtain ⟨y, hy, p₂⟩ := h₂
  have gs : IsForm (c + e) (g * s) := hg.mul q.hs
  have gt : IsForm (c + e) (g * t) := hg.mul q.ht
  have gg : IsForm (c + c) (g * g) := hg.mul hg
  obtain ⟨w, hw, p⟩ := kill (t • x - s • y) (sub_mem (F'.mulN q.ht hx _) (F'.mulN q.hs hy _)) <| by
    simp only [map_sub, map_smul]; exact as (sub_mem (F.mulZ q.hs p₂ (d + 2 • e + c)) (F.mulZ q.ht p₁ _))
  obtain ⟨w₁, h₁, w₂, h₂, r⟩ := (q''.pow 2).right _ (F''.mulN q.ht hw (d + a + a'))
  have r := m'.Z _ r
  simp only [map_sub, map_smul] at r
  obtain ⟨u, hu, r₁, r₂⟩ := (q'.pow 2).middle (d + a) (sub_mem (F'.mulN gs hx _) (m'.N _ (v := w₁) (as h₁)))
    (sub_mem (F'.mulN gt hy _) (m'.N _ (v := w₂) (as h₂))) (as (add_mem r (F'.mulZ q.ht p _)))
  have r₁ := m.Z (d + 2 • e) (as r₁ (e' := rfl))
  have r₂ := m.Z (d + 2 • e) (as r₂ (e' := rfl))
  simp only [map_sub, map_smul, z] at r₁ r₂
  exact ⟨u, as hu, as <| (q.pow 2).left d (sub_mem (F.mulN gg hv _) (m.N _ (v := u) (as hu)))
    (as (add_mem r₁ (F.mulZ gs p₁ _))) (as (add_mem r₂ (F.mulZ gt p₂ _)))⟩

end Mod
end GaussianFoundations.Points.Pencils
