import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.BaseEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.Statement

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Middle.Input
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Submodule FormsAsCovers.Summit.Robustness.Bridge
open scoped ENNReal NNReal Grand.Volume
variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P : Type} [Divisors P] {d N : ℕ}
  {X : Summit.Model P d} [Variety.Consts (Legs c) X.self.Fn] {far : Bool} {E : Scene c X N far} {T : ℚ} {m : ℝ≥0} (D : Input E T m)
set_option maxHeartbeats 800000

abbrev plain (ω : ℚ) (q) := (D.times q).sheaf (E.F q.1).gens ∅ (E.ρ q) rfl (E.base · q) (D.row ω · q)

theorem same_plain (ω t b) : Same E.T.G (E.T.lim (D.prod (D.row ω b) t)) (E.T.lim fun q => (D.plain ω q).row (degree E.ω E.base t b q)) := by
  have steady := ((D.based ω b).1.mono (V' := placed ∅) bot_le).isSteady E.F E.slopes ((D.lattices b).finite ω) (D.each ω b) D.times
    (fun q ψ => ⟨⟨⟨fun a : _ →+ D.V q => a ψ, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩) fun _ _ _ => rfl
  refine steady.same E.free E.nested
      (fun p q => le_iSup_of_le b ((D.times q).prod_mono ?_)) (E.len_rows D.times (fun _ _ _ => rfl) (U := D.row ω) steady (D.carried ω).1 (D.reached · ω _ |>.1) t)
  rw [add_sub_cancel_right, E.smul]; exact smul_le_smul_of_nonneg_left (E.le q) (by positivity)

namespace Sheet
variable {D} (S : D.Sheet) (M : Formal (Bridge.Terms E.f) S.k) [Fintype M.gen] (q : E.I × ℕ)

def block (p : M.gen × E.β) : Submodule (E.R q) (M.gen × Fin S.k → D.V q) := pi .univ fun x => ⨆ _ : x.1 = p.1, D.row S.ω p.2 q

abbrev shift (x : M.gen) := ((M.e + x.1.deg : ℚ) : ℝ) • E.ω q

def free : Sub (E.L q).𝒜 (onColumns (M.gen × Fin S.k) (S.carrier q).fn) :=
  ((D.times q).pi _).sheaf (E.F q.1).gens ∅ (E.ρ q) rfl (fun p => S.shift M q p.1 + E.base p.2 q) (S.block M q)

abbrev entries (o : M.Ω) (p : M.gen × Fin S.k) := p.1.1.q o p.2

abbrev wide := (S.free M q).map ((S.carrier q).isMap_mat (S.entries M))

theorem free_le (g) : (S.free M q).row g ≤ pi .univ fun p => (D.plain S.ω q).row (g - S.shift M q p.1) := iSup_le fun p => span_le.2 <| by
  rintro _ ⟨s, a, l, u, m, ξ, k, rfl⟩ x -
  replace k := k x trivial
  by_cases e : x.1 = p.1 <;> simp only [e, iSup_true, iSup_false] at k
  · exact mem_iSup_of_mem p.2 (subset_span ⟨s, by rwa [e, sub_sub], l, u, m, ξ x, k, rfl⟩)
  · exact Set.mem_of_eq_of_mem ((congrArg ((D.times q).mul _) k).trans (map_zero _)) (zero_mem _)

theorem wide_le (g) : (S.wide M q).row g ≤ ⨆ x : M.gen, (pi .univ fun _ => (D.plain S.ω q).row (g - S.shift M q x)).map ((S.carrier q).mat x.1.q) := by
  rintro _ ⟨ξ, m, rfl⟩
  exact Set.mem_of_eq_of_mem (funext fun o => by simp only [Finset.sum_apply, Carrier.mat_apply, Fintype.sum_prod_type])
    (sum_mem_iSup fun x => mem_map_of_mem (r := fun i => ξ (x, i)) fun i _ => S.free_le M q g m (x, i) trivial)

theorem top_le : (S.carrier q).top (E.ω q) M ≤ S.wide M q := fun g => iSup₂_le fun x m => map_le_iff_le_comap.2 <| iSup_le fun b => span_le.2 <| by
  classical
  rintro _ ⟨s, a, -, u, i, ξ, k, rfl⟩
  refine ⟨_, mem_iSup_of_mem (⟨x, m⟩, b) (subset_span ⟨s, by rwa [← sub_sub], (OpField.lies s).mono (by simp), u, i, fun p => if p.1 = ⟨x, m⟩ then ξ p.2 else 0, fun p _ => ?_, rfl⟩),
    funext fun o => ?_⟩
  · dsimp only; split_ifs with e; exacts [mem_iSup_of_mem e (S.le b _ q k _ trivial), zero_mem _]
  rw [Carrier.mat_apply, Carrier.mat_apply, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Fintype.sum_eq_single (⟨x, m⟩ : M.gen)]
    exacts [congrArg _ (congrArg ((D.times q).mul _) (ite_eq_left rfl)), fun y ne => (congrArg _ ((congrArg ((D.times q).mul _) (ite_eq_right ne)).trans (map_zero _))).trans (map_zero _)]

theorem len_free (g) : E.T.ℓ q ((S.free M q).row g) ⊥ ≤ ∑ p : M.gen × Fin S.k, E.T.ℓ q ((D.plain S.ω q).row (g - S.shift M q p.1)) ⊥ :=
  ((E.T.ℓ q).mono (S.free_le M q g) (pi_univ_bot.trans_le bot_le)).trans ((E.T.ℓ q).pi ..).le

theorem finite_free : (S.free M q).IsFinite := fun g => E.gauge q ▸ ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ =>
  ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun b _ => by simpa only [Set.image_empty] using D.finite_prod S.ω b q _) ((E.T.ℓ q).iSup_le_sum ..)) (S.len_free M q g)

theorem bounded_free (t b) : E.T.len (fun q => (S.free M q).row (degree E.ω E.base t b q)) (fun _ => ⊥) ≠ ∞ := by
  classical
  refine ne_top_of_le_ne_top ((ultralimit_sum ..).trans_ne (ENNReal.sum_ne_top.2 fun p _ => ?_)) (ultralimit_mono₂ fun q => S.len_free M q _)
  simp only [shift, AreRows.degree_sub]
  exact ((E.T.len_bot _).symm.trans (((D.same_plain S.ω _ b).eq (.of_eq rfl)).symm.trans (E.T.len_bot _))).trans_ne ((spans (D.based S.ω b).1 fun _ => le_rfl).lattices.finite _)

variable {S M}

theorem IsBuilt.near_lat (h : S.IsBuilt) (t b) :
    E.T.len (fun q => pi .univ fun _ => (D.plain S.ω q).row (degree E.ω E.base t b q)) (fun q => ((S.carrier q).lat none).row (degree E.ω E.base t b q)) = 0 := by
  obtain ⟨B⟩ := h
  have size := (D.same_plain B.sheet.ω t b).eq (.of_eq (rfl (a := ⊥)))
  have sound := B.isSound.len t b
  rw [gap_eq E.gauge, E.T.len_lim] at sound
  rw [E.T.len_bot, E.T.len_bot] at size
  have long : E.T.G (E.T.lim fun q => pi .univ fun _ : Fin B.sheet.k => (D.plain B.sheet.ω q).row (degree E.ω E.base t b q)) ⊥ ≤
      B.sheet.k * (D.rank b * c.Y.G (c.Y.Γ B.sheet.ω) ⊥) * .ofReal (max (t : ℝ) 0 ^ (2 * frank n - 2)) := by
    rw [← E.T.G.map_eq E.T.cols_injective, E.T.cols_pi, Submodule.map_bot, ← pi_univ_bot, E.T.G.pi, Fin.sum_const, nsmul_eq_mul, E.T.len_bot, ← size, mul_assoc]
    refine mul_le_mul_right (((spans (D.based _ b).1 fun _ => le_rfl).size t).trans ((mul_comm ..).trans_le (mul_le_mul' ?_ (by rw [one_mul])))) _
    exact (((Same.of_eq rfl).eq (D.lattices b).action.sub_bot).trans (((D.lattices b).isEven _).len_sub (E.T.len_of_le fun _ => le_rfl) (E.T.len_of_le fun _ => bot_le))).ge.trans
      (Ambient.IsShort.le ⟨_, le_rfl, D.free b⟩ _)
  exact (E.T.len_lim ..).symm.trans (same_of_long (E.T.G.eq_zero (E.T.lim_mono fun q => iSup_le fun a => ((D.times q).prod_le_pi (B.sheet.le a none q)).trans
    (pi_mono fun _ _ => le_iSup_of_le a (by simp only [Set.image_empty, le_refl])))) (ne_top_of_le_ne_top (by have := c.Y.finite B.sheet.ω; finiteness) long)
      (long.trans ((E.T.len_bot _).trans sound).ge)).2

theorem IsBuilt.near (h : S.IsBuilt) (src : ∀ x ∈ M.gen, x.src = none) (t b) : gap E.T.𝒰 (fun q => (S.wide M q).row (degree E.ω E.base t b q)) (S.top M t b) = 0 := by
  classical
  rw [gap_eq E.gauge, E.T.len_lim]
  refine bot_unique ((ultralimit_mono₂ fun q => ?_).trans ((ultralimit_sum ..).trans (Finset.sum_eq_zero (s := .univ) fun (x : M.gen) _ => h.near_lat (t - (M.e + x.1.deg)) b)).le)
  refine ((E.T.ℓ q).mono_left (S.wide_le M q _)).trans (((E.T.ℓ q).iSup_le_sum ..).trans (Finset.sum_le_sum fun x _ => ?_))
  simp only [← AreRows.degree_sub, ← src x x.2]
  exact ((E.T.ℓ q).anti_right (le_iSup₂_of_le x.1 x.2 le_rfl)).trans ((E.T.ℓ q).map_le ..)
end Sheet
end FormsAsCovers.Summit.Robustness.Middle.Input
