import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.KernelProducts
import Gln.GaussianModel.SteinbergForms.Variety.Jets.ConstantJets

namespace SteinbergForms.HodgeMetricFramesVote

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {R R' : Set Site}

section
variable {f : Ω.Map ι κ} {Q A B X Y : Ω.Sub Unit}

theorem graph_inf_pow (i : Indep f.graph Q) {x} (m : x ∈ Q.pow ι) : f x ∈ Q.pow κ := by
  obtain ⟨y, h⟩ := mem_map_fst.1 ((map_inf_pow i .fst).ge (Lin.Sub.mem_inf.2 ⟨by simp, m⟩))
  rw [Lin.Map.rel_graph.1 h.1]
  exact mem_pow.2 fun k => mem_pow.1 h.2 (.inr k)

theorem image_pow (i : Indep f.graph Q) : f.image (Q.pow ι) = f.range ⊓ Q.pow κ := by
  refine eq_of_le_of_rk_le (le_inf (f.image_mono le_top) (Lin.Map.image_le_iff.2 fun _ m => Lin.Map.mem_preimage.2 (graph_inf_pow i m))) ?_
  have a := f.rk_exact (Q.pow ι)
  rw [inf_comm, rk_inf_pow (by sites), rk_pow, ← f.rk_ker_add_range] at a
  rw [rk_inf_pow (by sites)]; linarith

omit [Tensor Ω] in
theorem range_copair {μ : Type} [Finite μ] (f : Ω.Map ι μ) (g : Ω.Map κ μ) : (f.copair g).range = f.range ⊔ g.range := by
  ext z; simp only [Lin.Map.mem_image, Lin.Sub.mem_sup, Lin.Map.copair_apply]
  exact ⟨fun ⟨x, _, e⟩ => ⟨_, ⟨_, trivial, rfl⟩, _, ⟨_, trivial, rfl⟩, e⟩, fun ⟨_, ⟨x, _, a⟩, _, ⟨z, _, b⟩, e⟩ => ⟨Sum.elim x z, trivial, by simpa [a, b]⟩⟩

theorem excess_preimage_eq_excess_image₂ (f : Ω.Map ι κ) (X Y) : exc X (f.preimage Y) = exc (f.image X) Y := by
  have a := f.rk_exact (X ⊓ f.preimage Y)
  rw [inf_assoc, inf_eq_right.2 (f.preimage_mono bot_le), f.image_inf_preimage] at a
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [f.rk_exact X]

theorem excess_mul_pow {X Y : Ω.Sub ι} (x : On Rᶜ X) (y : On Rᶜ Y) (a : On R A) (b : On R B) :
    exc (X ⊓ A.pow ι) (Y ⊓ A.pow ι ⊔ X ⊓ B.pow ι) ≤ exc X Y * exc A B := by
  have h := (isProduct_inf_pow (L := Ω) (ι := ι)).rk_sup (a := X ⊓ Y) (c := X) (b := A) (b' := A ⊓ B) (by sites) (by sites) (by sites) inf_le_left inf_le_left
  refine (excess_mono₃ le_rfl (d := X ⊓ (A ⊓ B).pow ι ⊔ X ⊓ Y ⊓ A.pow ι) ?_).trans_eq ?_
  · rw [Lin.Sub.pow_inf]; order
  · rw [excess_of_ge₂ (by rw [Lin.Sub.pow_inf]; order), h, rk_inf_pow (by sites), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; ring

theorem excess_inf_le_mul₂ (x : On Rᶜ X) (y : On Rᶜ Y) (a : On R A) (b : On R B) : exc (X ⊓ A) (Y ⊓ A ⊔ X ⊓ B) ≤ exc X Y * exc A B := by
  simpa only [pow_unit] using excess_mul_pow x y a b

theorem excess_inf_indep (x : Indep X Q) (y : Indep Y Q) : exc (X ⊓ Q) (Y ⊓ Q) = exc X Y * rk Q := isProduct_inf.excess_tensor_eq x y

end

variable [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P}

structure Setup (F : S.Ground) where
  Y : Type
  Likely : ℝ → Filter Y → Prop
  likely_mono {a b 𝓖} : Likely a 𝓖 → a ≤ b → Likely b 𝓖
  likely_inf {a b 𝓖 𝓗} : Likely a 𝓖 → Likely b 𝓗 → Likely (a + b) (𝓖 ⊓ 𝓗)
  pt : Y → P
  generic (y) : F.Generic (pt y)
  generates (y) : S.GeneratesAt F.frames (pt y)
  Form {ι κ : Type} [Finite ι] [Finite κ] : ℝ → (Y → Ω.Map ι κ) → Prop
  mat {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) : Form 0 fun _ => .ofMat f
  const {A : Ω.Sub Unit} {R : Set Site} : F.const A → R.Countable → On Rᶜ A → ∃ f : Ω.Map Unit Unit, Form 0 (fun _ => f) ∧ On Rᶜ f.graph ∧ f.range = A
  mono {ι κ : Type} [Finite ι] [Finite κ] {a b} {f : Y → Ω.Map ι κ} : Form a f → a ≤ b → Form b f
  add {ι κ : Type} [Finite ι] [Finite κ] {b} {f g : Y → Ω.Map ι κ} : Form b f → Form b g → Form b (f + g)
  comp {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {a b} {f : Y → Ω.Map κ μ} {g : Y → Ω.Map ι κ} :
    Form a f → Form b g → Form (a + b) fun y => (f y).comp (g y)
  move {b} {f f' : Y → Ω.Map Unit Unit} (g) : Form b f → (∀ y, (f' y).graph = perm g (f y).graph) → Form b f'

variable {F : S.Ground} (X : Setup F)

inductive Setup.Spanned (b : ℝ) (R : Set Site) : (X.Y → Ω.Sub Unit) → Prop
  | range {f : X.Y → Ω.Map Unit Unit} : X.Form b f → (∀ y, On R (f y).graph) → Spanned b R fun y => (f y).range
  | sup {A B} : Spanned b R A → Spanned b R B → Spanned b R (A ⊔ B)

def Setup.Chow (θ : ℝ) : Prop := ∀ B : Cell G, B.supp ⊆ S.nhd → ∃ᶠ w : ℝ in atTop, ∀ ε > 0, ∃ b, ∃ᶠ t : ℝ in 𝓝[>] 0, ∃ T ∈ F.frames, T.width = (fun _ => t * w) ∧
  ∃ R A 𝓖, R.Countable ∧ X.Spanned (t * b) R A ∧ (∀ y, A y ≤ T.space) ∧ X.Likely θ 𝓖 ∧ ∀ᶠ y in 𝓖, dist (A y) (T.K (X.pt y) (t • B)) ≤ ε * rk T.space

namespace Setup

theorem likely_finsetInf {I : Type} {a b 𝓖} {𝓗 : I → _} (h : X.Likely a 𝓖) (k : ∀ i, X.Likely b (𝓗 i)) (s : Finset I) :
    X.Likely (a + s.card * b) (𝓖 ⊓ s.inf 𝓗) := by
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons i s _ ih => rw [Finset.inf_cons, inf_left_comm, Finset.card_cons]; exact X.likely_mono (X.likely_inf (k i) ih) (by push_cast; linarith)

theorem spanned_top : X.Spanned 0 R ⊤ := by
  simpa [Lin.Map.range, Pi.top_def] using Spanned.range (R := R) (X.mat 1) fun _ => Class.HasMap.ofMat _

theorem spanned_bot : X.Spanned 0 R ⊥ := by
  simpa [Lin.Map.range, Pi.bot_def] using Spanned.range (R := R) (X.mat 0) fun _ => Class.HasMap.ofMat _

theorem spanned_const {A : Ω.Sub Unit} (c : F.const A) (k : R.Countable) : ∃ R', R ⊆ R' ∧ R'.Countable ∧ X.Spanned 0 R' fun _ => A := by
  obtain ⟨f, m, -, rfl⟩ := X.const c Set.countable_empty (by simp)
  obtain ⟨U, u, o⟩ := exists_on f.graph
  exact ⟨R ∪ U, by simp, k.union u, .range m fun _ => On.inr o⟩

namespace Spanned

variable {X} {a b : ℝ} {A B : X.Y → Ω.Sub Unit}

theorem on (h : X.Spanned b R A) (y) : On R (A y) := by
  induction h with
  | range _ o => exact Class.HasMap.image (o y) (Class.top _)
  | sup _ _ a b => exact Class.sup _ a b

theorem mono (h : X.Spanned a R A) (l : a ≤ b) (s : R ⊆ R') : X.Spanned b R' A := by
  induction h with
  | range f o => exact .range (X.mono f l) fun y => On.mono (o y) s
  | sup _ _ a b => exact a.sup b

theorem move (h : X.Spanned b R A) (g : Equiv.Perm Site) : X.Spanned b (g '' R) fun y => perm g (A y) := by
  induction h with
  | @range f h o =>
    let k (y) : Ω.Map Unit Unit := .ofGraph (perm g (f y).graph) (by simpa [-Lin.Map.graph_total] using congr(perm g $((f y).graph_total)))
      (by simpa [-Lin.Map.graph_functional] using congr(perm g $((f y).graph_functional)))
    have e (y) : (k y).graph = perm g (f y).graph := Lin.Map.graph_ofGraph ..
    convert Spanned.range (X.move g h e) fun y => e y ▸ On.image (o y) g using 2
    simp [Lin.Map.range, Lin.Map.image, e]
  | sup _ _ a b => simpa [Pi.sup_def] using a.sup b

theorem inf (h : X.Spanned a R A) (k : X.Spanned b R' B) (d : Disjoint R R') : X.Spanned (a + b) (R ∪ R') (A ⊓ B) := by
  induction h with
  | sup p q a b => convert a.sup b; ext1 y; exact Indep.sup_inf (On.indep (p.on y) (k.on y) d) (On.indep (q.on y) (k.on y) d)
  | @range f h o =>
    have r := (Spanned.range h o).on
    induction k with
    | sup p q a b => convert a.sup b; ext1 y; exact Indep.inf_sup (On.indep (r y) (p.on y) d) (On.indep (r y) (q.on y) d)
    | @range g k p =>
      convert Spanned.range (R := R ∪ R') (X.comp h k) fun y => Class.HasMap.comp (On.inl (o y)) (On.inr (p y)) with y
      simpa [Lin.Map.range] using (image_pow (f := f y) (Q := (g y).range) (by sites [o y, p y])).symm

theorem exists_form (h : X.Spanned b R A) :
    ∃ (ι : Type) (_ : Finite ι) (f : X.Y → Ω.Map ι Unit), X.Form b f ∧ (∀ y, On R (f y).graph) ∧ ∀ y, (f y).range = A y := by
  induction h with
  | range f o => exact ⟨_, _, _, f, o, fun _ => rfl⟩
  | sup _ _ a b =>
    obtain ⟨ι, _, f, h, o, e⟩ := a
    obtain ⟨κ, _, g, k, p, r⟩ := b
    refine ⟨_, inferInstance, fun y => (f y).copair (g y), ?_, fun y => Class.HasMap.copair (o y) (p y), fun y => ?_⟩
    · convert X.add (X.comp h (X.mat (.fst : Mat (ι ⊕ κ) _))) (X.comp k (X.mat .snd)) using 1
      · simp
      · ext; simp
    · rw [range_copair, e, r]; rfl

end Spanned

end SteinbergForms.HodgeMetricFramesVote.Setup
