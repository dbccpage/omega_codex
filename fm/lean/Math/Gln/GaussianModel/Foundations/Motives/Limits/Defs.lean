import Gln.GaussianModel.Foundations.Motives.FlagAutomorphisms
import Gln.GaussianModel.Foundations.Sites.Supports
import Gln.GaussianModel.Foundations.Slopes.Degree

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology Lin.Sub

structure SubspaceLimitRule (𝒰 : Ultrafilter ℕ) (L L' : Lin) [World L] [World L'] where
  le_atTop : (𝒰 : Filter ℕ) ≤ atTop
  To {ι : Type} [Finite ι] (X : ℕ → L.Sub ι) (Y : L'.Sub ι) : Prop
  to_top {ι : Type} [Finite ι] : To (ι := ι) (fun _ => ⊤) ⊤
  to_inf {ι : Type} [Finite ι] {X X' Y Y'} : To (ι := ι) X Y → To X' Y' → To (fun n => X n ⊓ X' n) (Y ⊓ Y')
  to_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y} : To X Y → To (fun n => (X n).map f) (Y.map f)
  to_comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y} : To X Y → To (fun n => (X n).comap f) (Y.comap f)
  to_perm {ι : Type} [Finite ι] (g) {X Y} : To (ι := ι) X Y → To (fun n => perm g (X n)) (perm g Y)
  tendsto_rk {ι : Type} [Finite ι] {X Y} : To (ι := ι) X Y → Tendsto (fun n => rk (X n)) 𝒰 (𝓝 (rk Y))
  complete {ι : Type} [Finite ι] {X : ℕ → L.Sub ι} : (∀ ε > 0, ∃ X' Y', To X' Y' ∧ ∀ᶠ n in 𝒰, dist (X' n) (X n) ≤ ε) → ∃ Y, To X Y
  ht_le {ι : Type} [Finite ι] {X Y} {C : ℝ} : To (ι := ι) X Y →
    (∀ ε > 0, ∀ᶠ n in 𝒰, ∃ Z, Bdl Z ∧ dist Z (X n) ≤ ε ∧ ht Z ≤ C + ε) → Bdl Y ∧ ht Y ≤ C
  divs : Submodule ℝ (L.Div × L'.Div)
  tendsto_vol {ι : Type} [Finite ι] {D : ι → L.Div} {D' : ι → L'.Div} {X Y} : To X Y → (∀ i, (D i, D' i) ∈ divs) →
    Tendsto (fun n => vol D (X n)) 𝒰 (𝓝 (vol D' Y))

namespace SubspaceLimitRule
variable {𝒰 : Ultrafilter ℕ} {L L' : Lin} [World L] [World L'] {Λ : SubspaceLimitRule 𝒰 L L'} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]
  {X X' : ℕ → L.Sub ι} {Y Y' : L'.Sub ι} {C : ℝ}

variable (𝒰) in
def IsTame (X : ℕ → L.Sub ι) : Prop := ∀ ε > 0, ∃ C, ∀ᶠ n in 𝒰, ∃ Z, Bdl Z ∧ dist Z (X n) ≤ ε ∧ ht Z ≤ C

theorem IsTame.of_ht_le (h : ∀ᶠ n in 𝒰, Bdl (X n) ∧ ht (X n) ≤ C) : IsTame 𝒰 X :=
  fun _ e => ⟨C, h.mono fun n h => ⟨X n, h.1, by simpa using e.le, h.2⟩⟩

def lim (Λ : SubspaceLimitRule 𝒰 L L') (X : ℕ → L.Sub ι) : L'.Sub ι := Classical.epsilon (Λ.To X)

theorem to_lim (h : ∃ Y, Λ.To X Y) : Λ.To X (Λ.lim X) := Classical.epsilon_spec h

theorem to_bot (Λ : SubspaceLimitRule 𝒰 L L') : Λ.To (ι := ι) (fun _ => ⊥) ⊥ := by
  have e {L : Lin} : (⊤ : L.Sub ι).map (0 : Mat ι ι) = ⊥ := by ext; simp [eq_comm]
  simpa only [e] using Λ.to_map (0 : Mat ι ι) Λ.to_top

namespace To

protected theorem inf (h : Λ.To X Y) (h' : Λ.To X' Y') : Λ.To (fun n => X n ⊓ X' n) (Y ⊓ Y') := Λ.to_inf h h'
protected theorem map (h : Λ.To X Y) (f : Mat ι κ) : Λ.To (fun n => (X n).map f) (Y.map f) := Λ.to_map f h
protected theorem comap (h : Λ.To X Y) (f : Mat κ ι) : Λ.To (fun n => (X n).comap f) (Y.comap f) := Λ.to_comap f h
protected theorem perm (h : Λ.To X Y) (g) : Λ.To (fun n => perm g (X n)) (perm g Y) := Λ.to_perm g h

protected theorem prod {X'} {Y' : L'.Sub κ} (h : Λ.To X Y) (h' : Λ.To X' Y') : Λ.To (fun n => (X n).prod (X' n)) (Y.prod Y') :=
  (h.comap _).inf (h'.comap _)

protected theorem sup (h : Λ.To X Y) (h' : Λ.To X' Y') : Λ.To (fun n => X n ⊔ X' n) (Y ⊔ Y') := by
  simpa only [Lin.Sub.sup_eq_map] using (h.prod h').map _

protected theorem finsetInf {β : Type*} {s : Finset β} {X : β → ℕ → L.Sub ι} {Y} (h : ∀ a ∈ s, Λ.To (X a) (Y a)) :
    Λ.To (fun n => s.inf (X · n)) (s.inf Y) := by
  induction s using Finset.cons_induction with
  | empty => exact Λ.to_top
  | cons a s _ i => rw [Finset.forall_mem_cons] at h; simpa only [Finset.inf_cons] using h.1.inf (i h.2)

protected theorem finsetSup {β : Type*} {s : Finset β} {X : β → ℕ → L.Sub ι} {Y} (h : ∀ a ∈ s, Λ.To (X a) (Y a)) :
    Λ.To (fun n => s.sup (X · n)) (s.sup Y) := by
  induction s using Finset.cons_induction with
  | empty => exact Λ.to_bot
  | cons a s _ i => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sup_cons] using h.1.sup (i h.2)

protected theorem inter {X : α → ℕ → L.Sub ι} {Y} (h : ∀ a, Λ.To (X a) (Y a)) : Λ.To (fun n => inter (X · n)) (inter Y) :=
  .finsetInf fun a _ => h a

protected theorem pi {X : α → ℕ → L.Sub ι} {Y} (h : ∀ a, Λ.To (X a) (Y a)) : Λ.To (fun n => Lin.Sub.pi (X · n)) (Lin.Sub.pi Y) :=
  .inter fun a => (h a).comap _

protected theorem sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, ℕ → L.Sub (ι a)} {Y : ∀ a, L'.Sub (ι a)} (h : ∀ a, Λ.To (X a) (Y a)) :
    Λ.To (fun n => sigma (X · n)) (sigma Y) := .inter fun a => (h a).comap _

protected theorem reindex (h : Λ.To X Y) (e : ι ≃ κ) : Λ.To (fun n => (X n).reindex e) (Y.reindex e) := h.comap _
protected theorem left (h : Λ.To X Y) (κ : Type) [Finite κ] : Λ.To (fun n => (X n).left κ) (Y.left κ) := .inter fun _ => h.comap _
protected theorem right (h : Λ.To X Y) (κ : Type) [Finite κ] : Λ.To (fun n => (X n).right κ) (Y.right κ) := .inter fun _ => h.comap _

protected theorem pow {X} {Y : L'.Sub Unit} (h : Λ.To X Y) (κ : Type) [Finite κ] : Λ.To (fun n => (X n).pow κ) (Y.pow κ) :=
  .inter fun _ => h.comap _

protected theorem tens {X'} {Y' : L'.Sub κ} (h : Λ.To X Y) (h' : Λ.To X' Y') : Λ.To (fun n => (X n).tens (X' n)) (Y.tens Y') :=
  (h.left κ).inf (h'.right ι)

protected theorem relImage {R} {R' : L'.Sub (ι ⊕ κ)} (r : Λ.To R R') (h : Λ.To X Y) : Λ.To (fun n => (R n).relImage (X n)) (R'.relImage Y) :=
  ((h.comap _).inf r).map _

protected theorem relPreimage {R} {R' : L'.Sub (κ ⊕ ι)} (r : Λ.To R R') (h : Λ.To X Y) :
    Λ.To (fun n => (R n).relPreimage (X n)) (R'.relPreimage Y) := ((h.comap _).inf r).map _

theorem aut {X} {Y : L'.Sub Unit} (h : Λ.To X Y) {τ : ℕ → Aut L} {τ' : Aut L'} (g : Λ.To (fun n => Aut.graph (τ n)) (Aut.graph τ')) :
    Λ.To (fun n => τ n • X n) (τ' • Y) := g.relImage h

theorem tendsto_rk (h : Λ.To X Y) : Tendsto (fun n => rk (X n)) 𝒰 (𝓝 (rk Y)) := Λ.tendsto_rk h

theorem tendsto_excess₂ (h : Λ.To X Y) (h' : Λ.To X' Y') : Tendsto (fun n => exc (X n) (X' n)) 𝒰 (𝓝 (exc Y Y')) :=
  (h.sup h').tendsto_rk.sub h'.tendsto_rk

theorem tendsto_dist (h : Λ.To X Y) (h' : Λ.To X' Y') : Tendsto (fun n => dist (X n) (X' n)) 𝒰 (𝓝 (dist Y Y')) :=
  (h.tendsto_excess₂ h').add (h'.tendsto_excess₂ h)

theorem dist_le (h : Λ.To X Y) (h' : Λ.To X' Y') (e : ∀ᶠ n in 𝒰, dist (X n) (X' n) ≤ C) : dist Y Y' ≤ C :=
  le_of_tendsto (h.tendsto_dist h') e

theorem le' (h : Λ.To X Y) (h' : Λ.To X' Y') (e : ∀ᶠ n in 𝒰, X n ≤ X' n) : Y ≤ Y' :=
  excess_eq_zero₂.1 ((le_of_tendsto (h.tendsto_excess₂ h') (e.mono fun _ e => (excess_eq_zero₂.2 e).le)).antisymm (exc_nonneg ..))

theorem le (h : Λ.To X Y) (h' : Λ.To X' Y') (e : ∀ n, X n ≤ X' n) : Y ≤ Y' := h.le' h' (.of_forall e)
theorem unique (h : Λ.To X Y) (h' : Λ.To X Y') : Y = Y' := (h.le h' fun _ => le_rfl).antisymm (h'.le h fun _ => le_rfl)
theorem lim_eq (h : Λ.To X Y) : Λ.lim X = Y := (to_lim ⟨_, h⟩).unique h

theorem of_near (h : ∀ ε > 0, ∃ X' Y', Λ.To X' Y' ∧ (∀ᶠ n in 𝒰, dist (X' n) (X n) ≤ ε) ∧ dist Y' Y ≤ ε) : Λ.To X Y := by
  obtain ⟨Z, z⟩ := Λ.complete fun ε e => let ⟨_, _, t, a, _⟩ := h ε e; ⟨_, _, t, a⟩
  convert z
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨X', Y', t, a, b⟩ := h _ (half_pos e)
  linarith [t.dist_le z a, dist_triangle_left Y Z Y']

theorem congr_dist (h : Λ.To X Y) (e : Tendsto (fun n => dist (X n) (X' n)) 𝒰 (𝓝 0)) : Λ.To X' Y :=
  of_near fun _ p => ⟨_, _, h, e.eventually_le_const p, by simpa using p.le⟩

theorem congr (h : Λ.To X Y) (e : ∀ᶠ n in 𝒰, X n = X' n) : Λ.To X' Y :=
  h.congr_dist (tendsto_const_nhds.congr' (e.mono fun n e => by simp [e]))

theorem ht_le (h : Λ.To X Y) (e : ∀ᶠ n in 𝒰, Bdl (X n) ∧ ht (X n) ≤ C) : Bdl Y ∧ ht Y ≤ C :=
  Λ.ht_le h fun ε p => e.mono fun n e => ⟨X n, e.1, by simpa using p.le, by linarith⟩

theorem ht_le_of_tendsto {a : ℕ → ℝ} (h : Λ.To X Y) (e : ∀ᶠ n in 𝒰, Bdl (X n) ∧ ht (X n) ≤ a n) (t : Tendsto a 𝒰 (𝓝 C)) : Bdl Y ∧ ht Y ≤ C :=
  Λ.ht_le h fun ε p => (e.and (t.eventually_le_const (lt_add_of_pos_right C p))).mono fun n e =>
    ⟨X n, e.1.1, by simpa using p.le, e.1.2.trans e.2⟩

theorem neutral (h : Λ.To X Y) (e : ∀ᶠ n in 𝒰, Neutral (X n)) : Neutral Y := neutral_iff_le.2 (h.ht_le (e.mono fun _ => neutral_iff_le.1))

theorem on {S : Set Site} (h : Λ.To X Y) (e : ∀ᶠ n in 𝒰, On S (X n)) : On S Y := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable_family fun n : {n // On S (X n)} => n.2
  exact ⟨T, l, c, fun g f => ((h.perm g).congr (e.mono fun n e => On.fixed (o ⟨n, e⟩) f)).unique h⟩

theorem tendsto_vol {D : ι → L.Div} {D' : ι → L'.Div} (h : Λ.To X Y) (d : ∀ i, (D i, D' i) ∈ Λ.divs) :
    Tendsto (fun n => vol D (X n)) 𝒰 (𝓝 (vol D' Y)) := Λ.tendsto_vol h d

variable {V : L.Div} {V' : L'.Div}

theorem tendsto_lenAt (h : Λ.To X Y) (d : (V, V') ∈ Λ.divs) (f : Mat ι κ) : Tendsto (fun n => lenAt V f (X n)) 𝒰 (𝓝 (lenAt V' f Y)) :=
  ((h.map _).tendsto_vol (by rintro (i | i); exacts [zero_mem Λ.divs, neg_mem d])).neg

theorem _root_.GaussianFoundations.Motives.SubspaceLimitRule.degree_eq₂ (d : (V, V') ∈ Λ.divs) : ddeg V = ddeg V' := by
  simpa using Λ.tendsto_vol (ι := Unit) Λ.to_top fun _ => d

theorem tendsto_distAt (h : Λ.To X Y) (h' : Λ.To X' Y') (d : (V, V') ∈ Λ.divs) :
    Tendsto (fun n => distAt V (X n) (X' n)) 𝒰 (𝓝 (distAt V' Y Y')) := by
  simp only [distAt, degree_eq₂ d]
  exact (((((h.prod h').tendsto_lenAt d _).const_mul _).div_const _).sub h.tendsto_rk).sub h'.tendsto_rk

end To

theorem smul_mem_divisors {V : L.Div} {V' : L'.Div} (d : (V, V') ∈ Λ.divs) (c : ℝ) : (c • V, c • V') ∈ Λ.divs := Λ.divs.smul_mem c d

def fixed (Λ : SubspaceLimitRule 𝒰 L L) : Class L := ⟨fun X => Λ.To (fun _ => X) X, Λ.to_top, To.inf, (To.map · _), (To.comap · _)⟩

theorem closed_fixed (Λ : SubspaceLimitRule 𝒰 L L) : Λ.fixed.Closed := fun _ _ => isClosed_of_closure_subset fun _ h => To.of_near fun ε e =>
  let ⟨_, m, d⟩ := Metric.mem_closure_iff.1 h ε e
  have d := (dist_comm ..).trans_le d.le
  ⟨_, _, m, .of_forall fun _ => d, d⟩

end SubspaceLimitRule
end GaussianFoundations.Motives
