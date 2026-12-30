import Gln.GaussianModel.SteinbergForms.Theta.Torus.Basic
import Gln.GaussianModel.SteinbergForms.Theta.Adic.Regular
import Gln.GaussianModel.SteinbergForms.Theta.Faithful.RankBounds
import Gln.GaussianModel.MaassForms.RichFields.AmbientField

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology GaussianFoundations Maass Abelian Matrix
open Fintype (card)
open scoped ComplexOrder

theorem Family.Fills.of_map {K K' : Lin} [Tensor K] [Complete K] [IsRich K] [Tensor K'] [Complete K'] {A : Type} {x : Family K A} {x' : Family K' A} {g c}
    (h : x'.Fills g c) (j : Galois.SitedFieldEmbedding K K') (c0 : 0 < c) (e : ∀ w > 0, ((x w).map j).Equiv (x' w)) : x.Fills g c := by
  refine ⟨fun p => ?_, fun {α _ w w' δ η} w0 e0 l k a p Y => ?_⟩
  · have r := (h.regular (p.map j)).congr (x' := x.map j) fun w z => (e w z).symm
    exact ⟨c0, fun z a b => (r.mass z a b).trans_eq ((p.config x _ _).mass_map j), fun z a b u v =>
      (Config.fills_map _ _ j).1 ((r.fills z a b u v).anti (Config.map_span ..).le)⟩
  have : 0 < δ := pos_of_mul_pos_right (e0.trans_le l) c0.le
  have := h.rk_span_le w0 e0 l k a p fun k => j (Y k)
  rwa [← e w' (by linarith), ← ((e w w0).comap _).span_eq, ← Config.map_comap, ← Config.map_comap, Config.count_map, ← Config.map_span, j.rk_eq] at this

namespace Polarised
variable {V ι α : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Nonempty ι] {A : Torus V ι} [A.Algebraic] {y : Polarised A} {τ : Scale} {C M c R w ν : ℝ}

theorem Lifts.adic_fills [SteinbergRankThree.Datum] (K : Lin) [Tensor K] [Complete K] [IsRich K] [SteinbergRankThree.AdicAction τ K] (num) (h : y.Lifts M) (m : 1 ≤ M) (c0 : 0 < c)
    (small : 16 * M * c ≤ 1) (size : (card ι * c) ^ card ι * y.size ≤ 1) : (y.adic K num).Fills (card ι) c := by
  have le {ν t : ℝ} (v : 0 < ν) (l : ν ≤ c * t) : 0 < t ∧ 16 * (M * ν) ≤ t :=
    have := pos_of_mul_pos_right (v.trans_le l) c0.le
    ⟨this, by grw [l]; nlinarith⟩
  refine ⟨fun p => ⟨c0, fun {t ν} _ v l => ?_, fun {s t ν ν'} z v _ l l' => ?_⟩, fun {α _ w w' δ η} w0 e0 l k a p Y => ?_⟩
  · obtain ⟨z, l⟩ := le v l
    refine le_trans ((le_div_iff₀ y.size_pos).2 (le_of_eq_of_le ?_ (mul_le_of_le_one_right (by positivity) size))) (h.le_mass (K := K) num z v (by linarith) p.probe)
    rw [← mul_assoc, ← mul_pow]; congr 2; field
  · have e := v.trans_le l
    obtain ⟨a, b⟩ := le e le_rfl
    exact h.fills (δ := (t - s) / 5) num e (by positivity) (by linarith) (by linarith [p.degree_pos]) (by linarith) v l _ _ (fun _ => by nlinarith) _ l'
  obtain ⟨d0, b⟩ := le e0 l
  exact h.rk_span_le num e0 d0 (by linarith) w0 k e0 le_rfl a (p · |>.1) (o := (p · |>.2)) (by simp) Y

variable (ι) in
theorem exists_fills (C : ℝ) : ∃ c > 0, ∀ {V : Type} [AddCommGroup V] [Module ℚ V] {A : Torus V ι} [A.Algebraic] {y : Polarised A}, y.Round C →
    ∀ {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) [HasAdic W] (γ), (y.family W γ).Fills (card ι) c := by
  let M := max 1 (4 * (2 * card ι + 1) / liftableJetThickness ι C)
  obtain ⟨c, c0, a, b⟩ := (((Continuous.tendsto (f := fun c => 16 * M * c) (by fun_prop) 0).eventually_le_const (u := 1) (by simp)).and
    ((Continuous.tendsto (f := fun c => (card ι * c) ^ card ι * C) (by fun_prop) 0).eventually_le_const (u := 1) (by simp))).exists_gt
  refine ⟨c, c0, fun {V _ _ A _ y} r τ L _ W _ γ => ?_⟩
  obtain ⟨_, K, _, _, _, _, ⟨j⟩⟩ := HasAdic.out (W := W)
  have := isRich_of_hasSwaps (HasAdic.swaps W)
  exact (Lifts.adic_fills (M := M) K _ (fun v l => r.lifts v (lt_of_le_of_lt (by gcongr; exact le_max_right ..) l)) (le_max_left ..) c0 a
    (by grw [r.size_le]; exact b)).of_map j.toSitedFieldEmbedding c0 fun _ => y.map_family W γ j

variable {L : Lin} [World L] (W : AllFields τ L) [HasAdic W] (γ : Qbar →+* Qbar)

theorem Covers.determines [Finite α] {Λ : Submodule ℤ V} (c : y.Covers Λ R) (h : 0 < w) (big : 64 * w * R < ν) (a : V) {p : α → V × ℝ}
    (all : ∀ b ∈ Λ, ∃ k, (p k).1 - (a + b) ∈ y.Λ ∧ ν ≤ (p k).2) : ((y.family W γ w).comap p).Determines := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨b, Q, f, e⟩ := y.exists_family_eq W h
  have key (s : Finset α) : Low (fun i => s.inf fun k => b.ker (p k) i) ∧ s.inf (fun k => admissibleCommonKer W γ Q (b.ker (p k))) = admissibleCommonKer W γ Q fun i => s.inf fun k => b.ker (p k) i := by
    induction s using Finset.induction with
    | empty => exact ⟨⟨_, adm_map (Rat.castHom _) .zero, by simp⟩, ((f.admissibleCommonKer_eq (Rat.castHom _) .zero (by simp)).trans (by simp [ker_zero_map])).symm⟩
    | insert k s _ h => simp only [Finset.inf_insert]; exact ⟨(b.low _).inf h.1, by rw [f.admissibleCommonKer_inf (b.low _) h.1, h.2]⟩
  rw [e]
  refine (Config.count_eq fun _ => (On _).bot).trans (rk_eq_zero.2 (.trans (by ext; simp) ((key .univ).2.trans (f.admissibleCommonKer_bot γ ?_))))
  filter_upwards [b.mem, b.indep, (b.classes h).1, (b.classes h).eventually_le (w := 2 * w) y.posDef.1 (by convert y.posDef.smul h using 1; module)] with i m indep cls l
  have N : (0 : ℝ) < τ.N i := mod_cast τ.N_pos i
  refine eq_bot_iff.2 fun x z => funext (Fintype.linearIndependent_iff.1 indep x ?_)
  have s := sum_mem (t := .univ) fun u _ => Submodule.smul_mem _ (x u) (m u)
  refine c.eq_zero (ν := ν * τ.N i) (by positivity) l s (by nlinarith) a fun v k => ?_
  obtain ⟨k, d, l⟩ := all v k
  obtain ⟨t, e⟩ := exists_smul_jet (cls.2.rational cls.1) d
  exact e _ s ▸ Submodule.smul_mem _ t (by simpa using y.mem_vanishingCombinations.1 (y.antitone_kernels (F := b.sec) (p k).1 i l (Submodule.mem_finsetInf.1 z k (by simp))))

end SteinbergForms.Theta.Polarised
