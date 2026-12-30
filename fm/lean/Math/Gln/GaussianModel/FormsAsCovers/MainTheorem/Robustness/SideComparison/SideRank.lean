import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.SideSum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ShortLattice.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.SheetData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SandwichedSubquotients

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness
open RamanujanBound Submodule Finset
open scoped ENNReal NNReal Grand.Volume

section
variable {G B S R V : Type} [AddCommGroup G] [Ring B] [SetLike S B] {𝒜 : G → S} [Ring R] [AddCommGroup V] [Module R V] {φ : B →+* Module.End R V} {A C : Sub 𝒜 φ}
  [BigLength R] [Gauged R]

theorem Sub.gauge_pi (A C : Sub 𝒜 φ) (ν a) : Gauged.gauge ((A.pi (Fin ν)).row a) ((C.pi (Fin ν)).row a) = ν * Gauged.gauge (A.row a) (C.row a) :=
  (QuaternionForms.Gauge.pi ..).trans (by simp)

theorem Sub.IsFinite.copies (h : A.IsFinite) (ν) : (A.pi (Fin ν)).IsFinite := fun a => by
  rw [← pi_univ_bot]; exact (QuaternionForms.Gauge.pi ..).trans_ne (ENNReal.sum_ne_top.2 fun _ _ => h a)

theorem Sub.IsFinite.nonempty_succ [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜] (h : A.IsFinite) (C : Sub 𝒜 φ) (ν) :
    Nonempty ((A.pi (Fin (ν + 1))).sp (C.pi _) ≅ A.sp C ⊞ (A.pi (Fin ν)).sp (C.pi _)) := by
  let e := (Fin.consLinearEquiv R fun _ : Fin (ν + 1) => V).toLinearMap
  have a : IsMap φ (onColumns _ φ) (e ∘ₗ .inl ..) := fun x _ => funext (Fin.cases rfl fun _ => (map_zero (φ x)).symm)
  have b : IsMap (onColumns _ φ) (onColumns _ φ) (e ∘ₗ .inr ..) := fun x _ => funext (Fin.cases (map_zero (φ x)).symm fun _ => rfl)
  have eq (A : Sub 𝒜 φ) : A.pi (Fin (ν + 1)) = A.map a ⊔ (A.pi _).map b := le_antisymm
    (fun D v m => Set.mem_of_eq_of_mem (funext (Fin.cases (add_zero _).symm fun _ => (zero_add _).symm) : v = e (v 0, 0) + e (0, Fin.tail v))
      (add_mem_sup (mem_map_of_mem (f := e ∘ₗ .inl ..) (m 0 trivial)) (mem_map_of_mem (f := e ∘ₗ .inr ..) (p := (A.pi _).row D) fun i => m i.succ)))
    fun D => sup_le (Submodule.map_le_iff_le_comap.2 fun _ m => Fin.cases (fun _ => m) fun _ _ => zero_mem _) 
      (Submodule.map_le_iff_le_comap.2 fun _ m => Fin.cases (fun _ => zero_mem _) m)
  refine h.nonempty_sum (h.copies ν) (h.copies _) (Nonempty.some ?_)
  rw [eq A, eq C]
  exact Sub.nonempty_sum a b (p := .proj 0) (q := .funLeft R V Fin.succ) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩
end

namespace Subs
variable {ι : Type} {𝒰 : Ultrafilter ι} {r N : ℕ} {L : ι → Ranks.Stage r} [∀ i, Gauged (L i).c.R] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (L i).c.R (V i)]
  {φ : ∀ i, (L i).B →+* Module.End (L i).c.R (V i)} {A C A' : Subs φ} {σ : (∀ i, (L i).Mod) → ℝ}

abbrev copies (A : Subs φ) (ν : ℕ) : Subs fun i => onColumns (Fin ν) (φ i) := fun i => (A i).pi _

theorem gap_copies (ν n) : gap 𝒰 (nth (copies A ν) n) (nth (copies C ν) n) = ν * gap 𝒰 (nth A n) (nth C n) :=
  ((ENNReal.Tendsto.const_mul (tendsto_gap ..) (by simp)).congr fun _ => (Sub.gauge_pi ..).symm).limsup_eq

variable (unit : ∀ i, (L i).κ.unit = ∅) (f : Fit 𝒰 N A C)
include unit f

theorem Fit.copies (ν) : Fit 𝒰 N (copies A ν) (copies C ν) :=
  ⟨fun i => by simp [unit], fun i => by simp [unit], (f.finite · |>.copies ν), fun n m => (gap_copies ν n).trans_ne (ENNReal.mul_ne_top (by simp) (f.bounded n m))⟩

theorem rank_copies (h : Ranks.IsRank 𝒰 N σ) (ν) : σ (sp (copies A ν) (copies C ν)) = ν * σ (sp A C) := by
  have step (ν) := rank_sum h f.isFit (f.copies unit ν).isFit (f.copies unit (ν + 1)).isFit fun i => ((f.finite i).nonempty_succ (C i) ν).some
  have one := rank_near h f (f.copies unit 1) (u := fun _ => .const) (fun _ _ _ => rfl) (fun _ _ => Submodule.map_le_iff_le_comap.2 fun _ m _ _ => m)
    fun _ _ => Submodule.map_le_iff_le_comap.2 fun _ m _ _ => m
  rw [sum_eq_zero fun n _ => by
    rw [error, gap_copies, gap_map, show (fun i => (nth (copies C 1) n i).comap .const) = nth C n from funext fun _ => Submodule.ext fun _ => ⟨(· 0 trivial), fun m _ _ => m⟩]
    simp [two_mul], mul_zero, abs_nonpos_iff] at one
  induction ν with
  | zero => rw [Nat.cast_zero, zero_mul]; linarith [step 0]
  | succ ν e => rw [step, e]; push_cast; ring

theorem rank_short (h : Ranks.IsRank 𝒰 N σ) (f' : Fit 𝒰 N A' C) {ν : ℕ} {δ : ℝ≥0}
    (rows : ∀ n ∈ Icc 1 N, ∃ U W top bot, (nth A n = W ∧ nth A' n = top ∧ nth C n = bot) ∧ W ≤ U ∧ gap 𝒰 U W = 0 ∧ gap 𝒰 U top = 0 ∧ ν * gap 𝒰 top (fun i => U i ⊔ bot i) ≤ δ) :
    |σ (sp (copies A ν) (copies C ν)) - ν * σ (sp A' C)| ≤ N * (N * δ) := by
  have near (n) (m : n ∈ Icc 1 N) : gap 𝒰 (nth A n) (nth A' n) = 0 ∧ ν * gap 𝒰 (nth A' n) (nth A n ⊔ nth C n) ≤ δ := by
    obtain ⟨U, _, _, _, ⟨rfl, rfl, rfl⟩, le, null, sub, fill⟩ := rows n m
    exact ⟨bot_unique ((gap_mono le le_rfl).trans sub.le), le_trans (mul_le_mul' le_rfl (gap_le_of_null gap_self (bot_unique ((gap_sup_le U _ (nth C n)).trans
      ((add_le_add ((gap_mono le_rfl le_sup_left).trans null.le) (gap_eq_zero le_sup_right).le).trans_eq (add_zero 0)))))) fill⟩
  rw [rank_copies unit f h, ← mul_sub, abs_mul, Nat.abs_cast]
  grw [rank_almost h f f' (u := fun _ => .id) (fun _ _ _ => rfl) (fun n m => bot_unique ((gap_mono (fun _ => (Submodule.map_id _).le) le_sup_left).trans (near n m).1.le))
    fun _ _ => gap_eq_zero fun _ => (Submodule.map_id _).le]
  rw [mul_left_comm, mul_sum]
  refine mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ (δ : ℝ) fun n m => ?_).trans (by simp)) N.cast_nonneg
  have := ENNReal.toReal_le_add ((mul_le_mul' le_rfl (gap_triangle (𝒰 := 𝒰) (nth A' n) (nth A n ⊔ nth C n) (nth C n))).trans ((mul_add ..).trans_le
    (add_le_add (near n m).2 (mul_le_mul' le_rfl ((gap_sup_le ..).trans_eq (by rw [gap_self, add_zero])))))) (by simp) (ENNReal.mul_ne_top (by simp) (f.bounded n m))
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal, error, Submodule.map_id] at this ⊢
  linarith
end Subs

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Join
open FormsAsCovers.Blur.ModuleRanks
variable {P : Type} [Divisors P] {d N ν : ℕ} {X X₁ : Summit.Model P d} {H : (convex P).Convex}

def Join.Side.Restricts {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [BigLength R] [Gauged R]
    (A : Side X₁ H R) (val : B → X.self.Fn) (hom : X₁.self.Fn → X.self.Fn) (deg : Deg H → G) (M : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) : Prop :=
  ∃ (φ : B →+* Module.End R A.V) (F K : Sub 𝒜 φ), F.IsFinite ∧ F.sp K = M ∧ (∀ x s, val x = Variety.ev (hom s) → φ x = A.y s) ∧
    ∀ a, A.G.row a = F.row (deg a) ∧ A.N.row a = F.row (deg a) ⊓ K.row (deg a)

theorem Join.Short.Slower.restricts {G B S R V : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [BigLength R]
    [Gauged R] [AddCommGroup V] [Module R V] (f : Slower X X₁) {φ : B →+* Module.End R V} {F : Sub 𝒜 φ} (fin : F.IsFinite) (K : Sub 𝒜 φ) (val) (deg : Deg H → G) (y : X.self.Fn →+* Module.End R V) (h k ν)
    (same : ∀ x s, val x = Variety.ev s → φ x = y s) :
    (f.side (y := y) (F := (F.row <| deg ·)) (K := (K.row <| deg ·)) ν h k).Restricts val f.hom deg ((F.pi (Fin ν)).sp (K.pi _)) :=
  ⟨_, F.pi _, K.pi _, fin.copies ν, rfl, fun x _ e => congrArg (LinearMap.compLeft · _) (same x _ e), fun _ => ⟨rfl, rfl⟩⟩

namespace Middle.Input.Sheet
variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} [Variety.Consts (Legs c) X.self.Fn] {far : Bool}
  {E : Scene c X N far} {T : ℚ} {m δ : ℝ≥0} {D : Input E T m} {S : D.Sheet} {M : Formal (Robustness.Bridge.Terms E.f) S.k}
set_option maxHeartbeats 400000

theorem fit_reading_top {K} (short : K ≤ N) (fin : M.gen.Finite) (C) : Subs.Fit E.T.𝒰 K (S.reading.top M) C := by
  have := fin.fintype
  refine ⟨S.reading.steady _, S.reading.steady _, fun q _ => ((S.finite_free M q).map _).mono (S.top_le M q) _, fun n m => ?_⟩
  rw [Robustness.Bridge.gap_eq E.gauge, E.T.len_lim]
  refine ne_top_of_le_ne_top (S.bounded_free M n (E.index n)) (Robustness.Bridge.ultralimit_mono₂ fun q => ?_)
  dsimp only
  rw [← E.eq n (Finset.Icc_subset_Icc_right short m) q]; exact ((E.T.ℓ q).mono (S.top_le M q _) ((Submodule.map_bot _).trans_le bot_le)).trans ((E.T.ℓ q).map_le ..)

theorem _root_.FormsAsCovers.Summit.Robustness.Carrier.row_twist {G B 𝒮 Λ F J : Type} [Fintype J] [AddCommGroup G] [Module ℝ G] [Ring B] [SetLike 𝒮 B] {𝒜 : G → 𝒮} [Ring Λ] [Ring F] {k}
    (C : Carrier 𝒜 Λ F k) (ω g : G) (A R : Set (Row F k J)) {e e' t t' : ℚ} (eq : t - e = t' - e') :
    (C.top ω ⟨e, A, R⟩).row ((t : ℝ) • ω + g) = (C.top ω ⟨e', A, R⟩).row ((t' : ℝ) • ω + g) ∧ (C.bot ω ⟨e, A, R⟩).row ((t : ℝ) • ω + g) = (C.bot ω ⟨e', A, R⟩).row ((t' : ℝ) • ω + g) := by
  obtain rfl := eq_add_of_sub_eq eq
  have same (a : ℚ) : ((t' - e' + e : ℚ) : ℝ) • ω + g - ((e + a : ℚ) : ℝ) • ω = (t' : ℝ) • ω + g - ((e' + a : ℚ) : ℝ) • ω := by push_cast; module
  have zero := same 0
  simp only [add_zero] at zero
  simp only [Carrier.span, Sub.sum_row, Sub.map_row, Sub.twist_row, Sub.row_sup, Sub.pi_row, same, zero, and_self]

theorem IsBuilt.exists_module (h : S.IsBuilt) (O : E.Over X₁ H) {𝓑 : Set E.β} {K} (short : K ≤ N) (sub : ∀ t ∈ Finset.Icc 1 K, (E.index t).1 ∈ 𝓑)
    (fin : M.gen.Finite) {x : Row (Robustness.Bridge.Terms E.f) S.k M.Ω}
    (near : ∀ t : ℕ, t ∈ Finset.Icc 1 K → ∀ b : E.β, gap E.T.𝒰 (S.top ⟨M.e, {x}, ∅⟩ t b) (S.top M t b) = 0 ∧ ν * gap E.T.𝒰 (S.top M t b) (fun q => S.top ⟨M.e, {x}, ∅⟩ t b q ⊔ S.bot M t b q) ≤ δ) :
    ∃ W : ∀ q, (E.L q).Mod, (∀ q, (S.side O 𝓑 M x ν q).Restricts (E.ρ q).val O.hom (O.deg q) (W q)) ∧ Ranks.IsFit E.T.𝒰 K W ∧
      ∀ σ, Ranks.IsRank E.T.𝒰 K σ → |σ W - ν * σ (Whole.read S M)| ≤ K * (K * δ) := by
  let A : Subs fun q => onColumns M.Ω (S.carrier q).fn := fun q => (S.short 𝓑 x M.e q).along ((S.reading.regrades q).onColumns _)
  have le : A ≤ S.reading.top ⟨M.e, {x}, ∅⟩ := fun q g => by have := S.short_le 𝓑 x M.e ∅ q (E.ψ q g); exact this
  have fit : Subs.Fit E.T.𝒰 K A (S.reading.bot M) := by
    have := (fit_reading_top (S := S) (M := ⟨M.e, {x}, ∅⟩) short (Set.finite_singleton x) (S.reading.bot M)).mono le le_rfl (S.reading.steady _) (S.reading.steady _); exact this
  refine ⟨Subs.sp (Subs.copies A ν) (Subs.copies (S.reading.bot M) ν), fun q => ?_, ?_, fun σ rank => ?_⟩
  · have := O.restricts (fit.finite q) (S.reading.bot M q) (E.ρ q).val (O.deg q) (D.onProduct M.Ω q) (S.stable O (S.short 𝓑 x M.e q)) (S.stable O ((S.carrier q).bot (E.ω q) M)) ν
      fun _ _ => congrArg (onColumns M.Ω ((D.times q).act TestsBoundedBy.odd))
    exact this
  · exact (fit.copies E.unit ν).isFit
  refine Subs.rank_short E.unit fit rank (fit_reading_top (S := S) short fin (S.reading.bot M)) fun t i => ?_
  have m := Finset.Icc_subset_Icc_right short i
  refine ⟨S.top ⟨M.e, {x}, ∅⟩ t (E.index t), fun q => (S.short 𝓑 x M.e q).row (Summit.Robustness.degree E.ω E.base t (E.index t) q), S.top M t (E.index t), S.bot M t (E.index t),
    ⟨funext fun q => ?_, funext fun q => ?_, funext fun q => ?_⟩, fun q => ?_, ?_, ?_⟩
  · exact congrArg (S.short 𝓑 x M.e q).row (E.eq t m q)
  · exact congrArg ((S.carrier q).top (E.ω q) M).row (E.eq t m q)
  · exact congrArg ((S.carrier q).bot (E.ω q) M).row (E.eq t m q)
  · exact S.short_le 𝓑 x M.e ∅ q _
  · exact h.near_short (sub t i) x M.e t
  exact near t i (E.index t)

end Middle.Input.Sheet
end FormsAsCovers.Summit.Robustness
