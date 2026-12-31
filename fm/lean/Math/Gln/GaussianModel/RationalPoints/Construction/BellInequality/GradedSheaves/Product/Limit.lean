import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Product.Stages
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.Power

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology Product
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U U₁ U₂ I ι : Type} [Finite ι]
  [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [AddCommGroup U₁] [Module ℝ U₁] [ShiftRightModule c.spectrum U₁]
  [AddCommGroup U₂] [Module ℝ U₂] [ShiftRightModule c.spectrum U₂] {k : Type} [Field k] [Module k L.M] [Scalars k L] {𝒰 : Ultrafilter I}
  {K K' K₁ K₁' K₂ : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K'] [Module k K'.M] [Linear k K'] [Ranked K₁] [Module k K₁.M] [Linear k K₁]
  [Ranked K₁'] [Module k K₁'.M] [Linear k K₁'] [Ranked K₂] [Module k K₂.M] [Linear k K₂]

theorem Piece.IsProd.eq_of_plain {P Q : Piece c U} {P₁ : Piece c U₁} {P₂ : Piece c U₂} {f₁ f₂} (p : P.IsProd P₁ P₂ f₁ f₂) (q : Q.IsProd P₁ P₂ f₁ f₂)
    (a : P.hi = P₁.hi ⊓ P₂.hi) (b : Q.hi = P₁.hi ⊓ P₂.hi) : P = Q := by
  have lo {P : Piece c U} (p : P.IsProd P₁ P₂ f₁ f₂) (a : P.hi = P₁.hi ⊓ P₂.hi) :=
    (right_eq_inf.2 (P.lo_le_hi.trans a.le)).trans (corner_between P₁.lo_le_hi P₂.lo_le_hi p.le_lo p.lo_le)
  exact (Piece.mk.injEq ..).mpr ⟨Vars.ext (p.axes.trans q.axes.symm) fun F m => (Finset.mem_union.1 (p.axes ▸ m)).elim
    (fun m => (p.left m).2.trans (q.left m).2.symm) fun m => (p.right m).2.trans (q.right m).2.symm,
    ShiftEquivariantMap.ext fun x => (p.probe x).trans (q.probe x).symm, (lo p a).trans (lo q b).symm, a.trans b.symm, Form.ext fun x => (p.form x).trans (q.form x).symm⟩

namespace Stages.Cofactor

structure Distributes (S : Set Site) (P : L.Sub ι → Prop) (T : L.Sub ι) : Prop where
  pow {Q : L.Sub Unit} : On S Q → P (Q.pow ι)
  inf {X Y} : P X → P Y → P (X ⊓ Y)
  sup {X Y} : P X → P Y → P (X ⊔ Y)
  eq {X Y} : P X → P Y → (X ⊔ Y) ⊓ T = X ⊓ T ⊔ Y ⊓ T

variable {W₀ W W' : Stages c U₁ I} {W₂ : Stages c U₂ I} (M : W₂.Cofactor U U₁) (e : W.sites = M.first) (φ : W.Frame)

def meet (X : W.Family ι) (T : W₂.Family ι) : (M.lex e φ).Family ι := fun n j => X n j.1 ⊓ T n j.2 ⊔ (M.lex e φ n j).bot

section
variable {P : L.Sub ι → Prop} {T : W₂.Family ι} (t : W₂.Has T) (d : ∀ n i, Distributes M.first P (T n i))
include t

theorem pow_inf_le (V Q n i) : Q.pow ι ⊓ T n i ≤ (M.times V i Q).pow ι :=
  (inf_le_inf_left _ ((t.has n i).le_top.trans (pow_mono (le_sup_left.trans (M.frame.hi_eq n i).ge)))).trans ((pow_inf ..).ge.trans (pow_mono le_sup_left))

include d

theorem induced_le {V} (a : W.Within V) (n j) {A B} (p : P A) (l : A ⊓ T n j.2 ≤ B) :
    (A ⊓ (W n j.1).top ⊔ (W n j.1).bot) ⊓ T n j.2 ≤ B ⊓ (M.lex e (W.frame _ _ a) n j).top ⊔ (M.lex e (W.frame _ _ a) n j).bot := by
  have d := d n j.2
  rw [d.eq (d.inf p (d.pow (e ▸ W.on_hi ..))) (d.pow (e ▸ W.on_lo ..)), inf_inf_distrib_right]
  exact sup_le_sup (inf_le_inf l (M.pow_inf_le t ..)) (M.pow_inf_le t ..)

theorem degeneration_le (D : Degeneration W₀ W) (a₀ a) {X} (p : ∀ n j, P (X n j)) (n j) :
    D.gr X n j.1 ⊓ T n j.2 ≤ (M.degeneration e D a₀ a).gr (M.meet _ _ X T) n j := by
  let good (A) := P A ∧ A ⊓ T n j.2 ≤ (M.degeneration e D a₀ a).sum (M.meet _ _ X T) n (D.over₁ n j.1, j.2)
  suffices h : good (D.sum X n (D.over₁ n j.1)) from M.induced_le e t d a n j h.1 h.2
  have d := d n j.2
  have sup (A) (a : good A) (B) (b : good B) : good (A ⊔ B) := ⟨d.sup a.1 b.1, (d.eq a.1 b.1).trans_le (sup_le a.2 b.2)⟩
  refine sup _ (Finset.sup_induction ⟨by simpa using d.pow (Class.bot _), inf_le_left.trans bot_le⟩ sup fun i m => ?_) _
    ⟨d.pow (e ▸ D.on_lo ..), le_sup_of_le_right (M.pow_inf_le t ..)⟩
  exact ⟨d.inf (p ..) (d.pow (e ▸ D.on_part ..)), le_sup_of_le_left (Finset.le_sup_of_le (b := (i, j.2)) (by simpa using m)
    ((inf_inf_distrib_right ..).trans_le (inf_le_inf le_sup_left (M.pow_inf_le t ..))))⟩

theorem refinement_le (R : Refinement W W') {V} (a : W.Within V) (a') {X} (p : ∀ n j, P (X n j)) (n j) :
    R.gr X n j.1 ⊓ T n j.2 ≤ (M.refinement e R a a').gr (M.meet _ _ X T) n j := M.induced_le (R.sites.trans e) t d a' n j (p ..) le_sup_left

end

theorem centred [FiniteDimensional ℝ U] [FiniteDimensional ℝ U₁] {g centre x v u} (h : W.Centred 𝒰 g centre (M.f₁ x) (M.f₁ v) u) (size : Tendsto (fun n => (W₂ n).size) 𝒰 (𝓝 1)) :
    (M.lex e φ).Centred 𝒰 (fun n j => g n j.1) (fun n j => Form.comap M.f₁ (centre n j.1) + Form.comap M.f₂ (W₂ n j.2).form) x v u := by
  have sum (n) (f : (W n).J → ℝ) : (M.lex e φ n).sum (fun j => (M.lex e φ n j).size * f j.1) = (W n).sum (fun j => (W n j).size * f j) * (W₂ n).size := by
    refine (Stage.sum_congr (M.lex e φ n) fun j => ?_).trans ((M.toProd W e).sum_mul n (fun j => (W n j).size * f j) fun j => (W₂ n j).size)
    have s : (M.lex e φ n j).size = (W n j.1).size * (W₂ n j.2).size := (((M.isPlain W e).frame φ M.frame).rk_eq n j).trans ((M.toProd W e).size_piece n j)
    rw [s, mul_right_comm]
  obtain ⟨C, l⟩ := h.moment
  refine ⟨(zero_mul (1 : ℝ) ▸ h.near.mul size).congr fun n => (sum n _).symm.trans (Stage.sum_congr _ fun j => ?_), |C| * 2, ?_⟩
  · filter_upwards [l, size.eventually_le_const one_lt_two] with n l s
    exact (sum n fun j => ‖g n j‖ ^ 4).trans_le (mul_le_mul (l.trans (le_abs_self C)) s (W₂ n).size_nonneg (abs_nonneg C))
  · simp only [add_sub_add_right_eq_sub, ← map_sub, Form.kappa_comap, Form.comap_apply]

variable {e φ} in
def Multiplies (Λ₁ : W.Limit 𝒰 k K₁) (Λ₂ : W₂.Limit 𝒰 k K₂) (Λ : (M.lex e φ).Limit 𝒰 k K) (l : Emb K₁ K) (r : Emb K₂ K) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : W.Family ι⦄ ⦃T A B⦄, Λ₁.To X A → Λ₂.To T B → Λ.To (M.meet e φ X T) (l A ⊓ r B)

variable {Λ₁ : W.Limit 𝒰 k K₁} {Λ₂ : W₂.Limit 𝒰 k K₂} {l : Emb K₁ K} {r : Emb K₂ K}

theorem exists_limit [c.C.toClass.HasScalars k] {P : Stages c U I} {p : P.Prod W W₂ M.f₁ M.f₂} (h : p.Plain) (sites : M.sites = P.sites) {Λ : P.Limit 𝒰 k K} {F}
    (G : Λ.Gives F) (a : Λ₁.Factors Λ 1 p.fst l) (b : Λ₂.Factors Λ 1 p.snd r) : ∃ Λ' : (M.lex e φ).Limit 𝒰 k K, Λ'.Gives F ∧ M.Multiplies Λ₁ Λ₂ Λ' l r := by
  let ρ : P.Raises (M.lex e φ) := ⟨fun n => .ofBijective _ (p.bijective n), sites, fun n j => (p.weight n j).symm, fun n j => by
    rw [(p.piece n j).eq_of_plain ((M.toProd W e).piece n (p.fst n j, p.snd n j)) (h n j) rfl]; exact ((M.isPlain W e).frame φ M.frame).raises.piece n _⟩
  refine ⟨_, (ρ.iso k).gives G, fun ι _ X T A B s t => ?_⟩
  have u := (a.apply s).inf (b.apply t)
  refine ⟨_, ⟨u.has, ρ.ext fun n j => ?_⟩, u⟩
  rw [ρ.up_index, (p.piece n j).induced_inf (s.has.has ..) (t.has.has ..), sup_assoc, sup_of_le_right (a := (P n j).bot) ((ρ.piece n j).bot_eq.ge.trans inf_le_right)]; rfl

variable {M e φ} {Λ : (M.lex e φ).Limit 𝒰 k K} (h : M.Multiplies Λ₁ Λ₂ Λ l r)
include h

theorem Multiplies.labels {g u} (a : Λ₁.Labels g u) : Λ.Labels (W := M.lex e φ) (fun n j => g n j.1) (u.image l) := fun B m z => by
  have t := h (a B m z) Λ₂.to_hi
  rw [show r ⊤ = ⊤ by simp, inf_top_eq] at t
  refine t.of_eq fun n j => ?_
  let ψ := (M.isPlain W e).frame φ M.frame
  by_cases m : g n j.1 ∈ B <;> simp only [meet, Stages.select, Set.mem_preimage, m, ite_true, ite_false, pow_unit]
  exacts [(ψ.hi_eq n j).symm, sup_eq_right.2 (le_sup_left.trans (ψ.le_lo n j))]

theorem Multiplies.commute {e' : W'.sites = M.first} {φ'} {Λ₁' : W'.Limit 𝒰 k K₁'} {Λ' : (M.lex e' φ').Limit 𝒰 k K'} {l' r'} (h' : M.Multiplies Λ₁' Λ₂ Λ' l' r')
    {γ : W.Family ι → W'.Family ι} {δ : (M.lex e φ).Family ι → (M.lex e' φ').Family ι} {ψ : Spec K₁ K₁'} {χ : Spec K K'}
    (a : ∀ {X A}, Λ₁.To X A → Λ₁'.To (γ X) (ψ A)) (b : ∀ {X A}, Λ.To X A → Λ'.To (δ X) (χ A))
    (le : ∀ {P T X}, W₂.Has T → (∀ n i, Distributes M.first P (T n i)) → (∀ n j, P (X n j)) → ∀ n j, γ X n j.1 ⊓ T n j.2 ≤ δ (M.meet e φ X T) n j) :
    (∀ A : K₁.Sub ι, χ (l A) = l' (ψ A)) ∧ ∀ B : K₂.Sub ι, χ (r B) = r' B := by
  have key {P X T A B} (s : Λ₁.To X A) (t : Λ₂.To T B) (d) (p) : l' (ψ A) ⊓ r' B ≤ χ (l A ⊓ r B) :=
    (h' (a s) t).le (b (h s t)) fun n j => sup_le (le (P := P) t.has d p n j) ((b (h s t)).has.has n j).bot_le
  refine ⟨fun A => (eq_of_le_of_rk_le ?_ (by simp)).symm, fun B => (eq_of_le_of_rk_le ?_ (by simp)).symm⟩
  · obtain ⟨X, s⟩ := Λ₁.exists_to A
    simpa using key (P := fun X => On M.first X) s Λ₂.to_top (fun n i => ⟨Class.pow _, Class.inf _, Class.sup _, fun x y =>
      sup_inf_pow (On.indep x (W₂.on_hi n i) M.disjoint) (On.indep y (W₂.on_hi n i) M.disjoint)⟩) (e ▸ s.has.on)
  · obtain ⟨T, t⟩ := Λ₂.exists_to B
    have d (n i) : Distributes M.first (fun X => ∃ Q : L.Sub Unit, On M.first Q ∧ Q.pow ι = X) (T n i) := by
      refine ⟨fun o => ⟨_, o, rfl⟩, ?_, ?_, ?_⟩ <;> rintro _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩
      · exact ⟨_, Class.inf _ x y, pow_inf ..⟩
      · exact ⟨_, Class.sup _ x y, pow_sup ..⟩
      · simpa only [inf_comm, pow_sup] using inf_pow_sup (On.indep x (t.has.on n i) M.disjoint).symm (On.indep y (t.has.on n i) M.disjoint).symm
    simpa using key Λ₁.to_top t d fun n j => ⟨_, e ▸ W.on_hi n j, rfl⟩

end Stages.Cofactor
end GaussianFoundations.Points.Construction.Flat
