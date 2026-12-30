import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.TranslatedInterior

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Submodule FormsAsCovers.Summit.Robustness.Bridge
open Grand.Variety (Consts ev od)
open QuaternionForms (Gauge)
open scoped ENNReal NNReal Grand.Volume

namespace Middle.Input
variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P : Type} [Divisors P] {d N k l l' J : ℕ}
  {X : Summit.Model P d} [Consts (Legs c) X.self.Fn] {far : Bool} {E : Scene c X N far} {T u w t : ℚ} {m : ℝ≥0} {η : ℝ} {𝓓 : Finset ℚ} {D : Input E T m} {Y : Scheme c.R k l}
  {slow : Y.IsSlow c T u w η} {s : Scheme.Size k l l' 𝓓} (B : D.Built slow s) {μ : ScaledLengthModel c.M.X}
  (F : E.Z.Framing (S := (E.F · |>.whole)) E.Q E.f E.clock (E.F · |>.gens) (fractions E.S E.𝓔) E.T 1 μ J) {U : ∀ q, Submodule (E.R q) (D.V q)} {b : E.β}
set_option maxHeartbeats 800000

theorem spans (based : IsBased E.k E.S E.T E.𝓔 ∅ U) (le : ∀ q, U q ≤ D.row u b q) : (pairs (S := (E.F · |>.whole)) E.Z E.clock (E.F · |>.gens) D.times).Spans (e := 2 * frank n - 2)
    E.Z E.Q E.clock E.T (onFrames (S := (E.F · |>.whole)) (fractions E.S E.𝓔)) 1 U (lattice (S := (E.F · |>.whole)) (E.F · |>.gens) D.times ∅ U) :=
  ((based.mono (V' := placed ∅) bot_le).isSteady E.F E.slopes (ne_top_of_le_ne_top ((D.lattices b).finite u) (ultralimit_mono₂ fun q => (E.T.ℓ q).mono_left (le q)))
    (fun i => ne_top_of_le_ne_top (D.each u b i) (ultralimit_mono₂ fun n => (E.T.ℓ (i, n)).mono_left (le _))) D.times
    (fun q ψ => ⟨⟨⟨fun a : _ →+ D.V q => a ψ, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩) fun _ _ _ => rfl).spans
      E.nested E.free.convex E.free.volumes E.free.holds.nonneg E.free.relative.lattices.runs

theorem near_frames (based : IsBased E.k E.S E.T E.𝓔 ∅ U) (le : ∀ q, U q ≤ D.row u b q) (top : t ≤ μ.τ) (l) :
    E.T.len (fun q => (U q).map ((D.times q).mul (F.v t q.1 l))) (D.prod U t) = 0 := (spans based le).near (u := (F.v t · l)) (F.exact t) (F.made t top · l)

theorem fill_frames (based : IsBased E.k E.S E.T E.𝓔 ∅ U) (le : ∀ q, U q ≤ D.row u b q) (top : t ≤ μ.τ) :
    E.T.len (D.prod U t) (fun q => ⨆ l, (U q).map ((D.times q).mul (F.v t q.1 l))) = 0 := by
  refine (E.T.len_lim ..).symm.trans (same_of_long ((E.T.len_lim ..).trans (bot_unique ((ultralimit_mono₂ fun q => (E.T.ℓ q).iSup_le_sum ..).trans ((ultralimit_sum ..).trans
    (Finset.sum_eq_zero fun l _ => near_frames F based le top l)).le))) ((E.T.len_bot _).trans_ne ((spans based le).lattices.finite t))
      ((E.T.len_bot _).trans_le (((spans based le).size t).trans ?_))).2
  obtain z | z := le_or_gt t 0; · simp [z, NeZero.ne (2 * frank n - 2)]
  rw [max_eq_left (by positivity), E.T.len_bot]
  have long := F.long t z top
  replace long := @long (fun _ => ⊥) (.of_tendsto (ε := 0) tendsto_const_nhds fun _ => by simp)
  rw [ultralimit_map] at long
  refine (mul_le_mul_left long _).trans (ultralimit_mul_ultralimit_le fun q => ?_)
  refine ((E.F q.1).plain.positive (Z := U q) (E.T.ℓ q) (.range (F.v t q.1)) ⊥ fun a m => ?_).trans ((E.T.ℓ q).mono (iSup_range ..).le bot_le)
  obtain ⟨a, rfl⟩ := (E.F q.1).plain.consts.le m; exact based.full q ((OpField.lies a).mono (by simp))

namespace Built
theorem is_gen {M} (good : E.terms.Good (Formal.gen M)) (t b) : ((((B.C b).lattices E.free E.nested).shadow (t - M.e)).pi M.Ω).IsUltralimitOf (B.sheet.top M t b)
    ((((B.C b).lattices E.free E.nested).body E.free.holds ((B.C b).lat E.Q) (D.prod (B.C b).nil)).span (Row.map E.terms.limit '' M.gen) (t - M.e)) := by
  classical exact ((B.C b).is_span E.free E.nested good _).of_same (B.rows.same_span E.free E.nested (fun _ => rfl) (B.eq · |>.2.2.1) good.1 M.e t b)

theorem isSound : B.sheet.IsSound := by
  classical
  refine ⟨fun t b => (B.len_lat none t b).trans (congrArg (· * _) ?_), fun M t b b' z good same maps => ?_⟩
  · rw [← E.T.len_bot, ← E.T.G.map_eq E.T.cols_injective, Submodule.map_bot, ← ((B.C b).same.2.2 none).eq (.of_eq rfl), Option.elim_none, ← pi_top .univ, Bridge.map_pi,
      ← pi_univ_bot, E.T.G.pi, Fin.sum_const, nsmul_eq_mul, (B.C b).same.1.eq (.of_eq rfl), E.T.len_bot, (B.eq b).1, ((D.free b).len _).antisymm (Ambient.IsShort.le ⟨_, le_rfl, D.free b⟩ _)]
    exact congrArg _ (((Same.of_eq rfl).eq (D.lattices b).action.sub_bot).trans (((D.lattices b).isEven _).len_sub (E.T.len_of_le fun _ => le_rfl) (E.T.len_of_le fun _ => bot_le))).symm
  obtain ⟨μ, J, eq, top⟩ := exists_comapScaledLengthModel (Y := c.M.X) one_pos (scaledLengthModels_top (t - M.e))
  obtain ⟨F⟩ := E.free.relative.nonempty_frames E.free.holds E.free.tame μ eq
  have key : E.T.len (fun q => (D.prod (B.C b).W (t - M.e) q).map ((D.times q).x (od (z q)))) (D.prod (B.C b').nil (t - M.e)) = 0 := by
    rw [(B.eq b).1, (B.eq b').2.1]
    refine null_le (fill_frames F (D.based Y.ω b).1 (fun _ => le_rfl) top) ((ultralimit_sum ..).trans (Finset.sum_eq_zero (s := .univ) fun l _ =>
      near_frames F (D.nil_based Y.ω b') (D.nil_le _ _) top l)) fun q => ((E.T.ℓ q).triangle ..).trans (add_le_add ((E.T.ℓ q).map_le ..)
        (le_trans ((E.T.ℓ q).mono_left ((Submodule.map_iSup ..).trans_le (iSup_mono fun l => ?_))) ((E.T.ℓ q).iSup_le_sum ..)))
    rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩
    exact ⟨_, ⟨maps q _ ξ m, maps q _ ξ m⟩, (D.x_frames F top ((Variety.lies_range_odd_oddEmbedding _).mono Set.subset_union_left) (by rw [Variety.map_oddEmbedding, same, Variety.map_oddEmbedding]) l ξ).symm⟩
  have nil := (E.T.len_lim ..).symm.trans (B.rows.same_nil E.free E.nested (fun _ => rfl) (V := sharedSites) (t - M.e) b').1
  rw [gap_eq E.gauge, E.T.len_lim]
  refine null_le (B.is_gen good t b).near ((ultralimit_sum ..).trans (Finset.sum_eq_zero (s := .univ) fun (_ : M.Ω) _ => null_le key nil fun q => (E.T.ℓ q).triangle ..)) fun q =>
    ((E.T.ℓ q).triangle ..).trans (add_le_add ((E.T.ℓ q).map_le ..) (le_trans ((E.T.ℓ q).mono (Bridge.map_pi ..).le (le_sup_of_le_right ?_)) ((E.T.ℓ q).pi ..).le))
  exact pi_mono fun _ _ => (congrArg (B.sheet.carrier q).nil.row (AreRows.degree_sub t M.e b' q)).ge
end Built
end FormsAsCovers.Summit.Robustness.Middle.Input
