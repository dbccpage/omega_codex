import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.VanishingOrder
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Equation
import Gln.GaussianModel.Foundations.Graphs.Boxes.Nakayama
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules Lin.Sub Filter Topology MeasureTheory Graphs Powers.Bands
open Maass (GraphIso)
variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] {Y : GaussianFoundations.Flow} {e : GaussianFoundations.Curve L Y} {θ ψ ψ' α : Y → ℝ} {δ ε : ℝ} {ι κ μ : Type} [Finite ι] [Finite κ]
  [Finite μ] [RegularDivisors L] [MovingDivisors e] [Graphs e] [PurePlaces e] [GraphHeights e] [GraphBoxes e]

theorem Triangle.excMod_le (t : Triangle e δ θ ψ) (h : Nice θ) (p : IsProfile ψ) (pos : 0 < mass θ) (d : e.square.Diagonal δ α) (G : Factor e.square) (z : 0 < ε) :
    ∀ᶠ y : e.Point in e.generic, excMod (y.graph θ) (y (G.K ψ)) (G.K α) ≤ ε := by
  have bdl := G.bundle_kernel_of_finite d.fin
  obtain ⟨n, small, wide, one⟩ := ((((tendsto_h1 (isSubbundlePair_bot bdl)).comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := -mass θ)))).eventually_le_const z).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (mass θ)).and (eventually_gt_atTop 0))).exists
  obtain ⟨F, w, off, tri⟩ := exists_triangle e G.countable one
  have out (φ) := On.mono (G.on_K φ) off.subset_compl_right; have r := F.rk_K h.1; have c := F.const_Γ (G.K α)
  have large := tri t h.1 h.2 pullback_one.ge pos (w ▸ wide) G off d.thin (Class.top _) (Class.top _) (G.alg_K α) (out α) le_rfl
  filter_upwards [Curve.fine, e.eventually_dom (e.alg_of_const c), e.eventually_dom (G.alg_K ψ), eventually_comap.1 F.val_K] with y fine a b v
  obtain ⟨m, v⟩ := v ⟨y, fine⟩ rfl θ h.1
  have up := F.length_le_excess (G.reg_K α) bdl (out α) (y.const (G.K ψ)) (y.on (out ψ)) (e.square.graph ⟨y, fine⟩ θ); have reg := fine.regular h.1; have k := e.C.bundle_of_constant (y.const (G.K ψ))
  rw [← v, e.square.degree_graph _ h.1] at up
  change excMod (Subtype.val (e.square.graph ⟨y, fine⟩ θ)) _ _ ≤ _ * exc _ (_ ⊔ y _) + _ at up
  rw [e.square_graph _ h.1, ← y.map_const c, ← y.emb.map_sup b m, y.emb.exc_apply_apply a (Class.sup _ b m), excMod_eq reg.integrable reg.nonneg bdl k, exc, ← sup_assoc,
    fine.integral_graph h.1.2.1, ← mass, w] at up
  rw [excMod_eq reg.integrable reg.nonneg k bdl, sup_comm, fine.integral_graph h.1.2.1, ← mass]
  have i := rk_sup_pow (On.indep (G.on_K ψ) (F.on_K θ) off)
  simp only [excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one, pow_unit, Function.comp, ← sub_eq_add_neg] at large i small; rw [w, max_eq_left (sub_nonneg.2 wide)] at r
  linear_combination up + small + (n : ℝ) * (large - i) + mass θ * y.emb.rk_eq b + (rk (G.K ψ) - rk (G.K α)) * r

theorem excMod_pow {A B : L.Sub Unit} (a : Bdl A) (b : Bdl B) {J} : excMod J (A.pow ι) (B.pow ι) = Nat.card ι * excMod J A B := by
  have this (v t) : excessAtDepth (A.pow ι) (B.pow ι) v t = Nat.card ι * excessAtDepth A B v t := by
    rw [excAt_eq (Class.pow _ a) (Class.pow _ b), excAt_eq a b, Sheaf.sheaf_pow a, Sheaf.sheaf_pow b, ← pow_sup, Places.tail_pow, rk_pow, Nat.card_unique (α := Unit)]
    ring
  simp only [excMod, excessUpToDepth, this, integral_const_mul]

theorem graphIso_val {P : Class L} (f : PHom P Ω) {Φ : L.Sub (ι ⊕ κ)} {X} (m : P Φ) (h : GraphIso Φ ⊥ X ⊥ ⊤) : GraphIso (f Φ) ⊥ (f X) ⊥ ⊤ :=
  ⟨by simpa [m] using congrArg (f ·) h.1, by simpa [m] using congrArg (f ·) h.2, by simpa [m] using congrArg (f ·) h.3, by simpa [m] using congrArg (f ·) h.4⟩

theorem graphIso_cut {Φ : Ω.Sub (ι ⊕ κ)} {U V X} (h : GraphIso Φ U V ⊥ ⊤) (bot : X ⊓ U = ⊥) (r : rk (X ⊓ V) = Nat.card κ) : GraphIso (Φ ⊓ X.comap .fst) ⊥ (X ⊓ V) ⊥ ⊤ := by
  have top : Φ.relImage X = ⊤ := eq_of_le_of_rk_le le_top (by rw [h.rk_relImage, excess_eq_rank_sub_rank_inf₂, inf_right_comm, bot]; simp [r])
  refine ⟨?_, .trans ?_ bot, .trans ?_ top, .trans ?_ h.slack⟩ <;> ext x
  · simp only [mem_map_fst, rel_inf, rel_comap_fst, Lin.Sub.mem_inf, h.mem_source]; tauto
  · simp only [Maass.mem_comap_inl, rel_inf, rel_comap_fst, Lin.Sub.mem_inf, h.mem_kernel, and_comm]
  · simp only [mem_map_snd, rel_inf, rel_comap_fst, mem_relImage, and_comm]
  · simp only [Maass.mem_comap_inr, rel_inf, rel_comap_fst, zero_mem, and_true]

theorem FactorDiagonalFamily.eventually_ratio (k : FactorDiagonalFamily e) (rich : (consts e).Rich) (x : Nice ψ) (pos : 0 < mass ψ) (z : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᶠ n in atTop, ∃ (N : ℕ) (Φ : L.Sub (Fin N ⊕ Unit)), letI K := ((k.F n).K (k.α i)).pow (Fin N)
      N * mass (k.α i) = n + 1 ∧ e.Alg Φ ∧ GraphIso Φ ⊥ (((k.F n).K ψ ⊓ (k.F n).T (mass ψ + mass (k.α i))).pow _) ⊥ ⊤ ∧ ∀ᶠ o : e.Point in e.generic,
        (∃ X, e.C X ∧ GraphIso (o Φ) ⊥ (X.pow _) ⊥ ⊤ ∧ ∀ u, (k.F n).K (Y.shift u (k.α i)) ⊓ X = ⊥) ∧
          ∀ᶠ y : e.Point in e.generic, NearIso (ratio K (y Φ) (o Φ)) 0 ∧ HasDiv (y.graph ψ - o.graph ψ) (ratio K (y Φ) (o Φ)) (5 * ε) := by
  have van {ψ} (x : Nice ψ) (pos : 0 < mass ψ) : ∀ᶠ i in atTop, ∀ n, ∀ᶠ y : e.Point in e.generic,
      excMod (y.graph ψ) (y ((k.F n).K ψ)) ((k.F n).K (k.α i)) ≤ 2 * ε * (1 - rk ((k.F n).K (k.α i))) := by
    obtain ⟨θ, w, heavy, -⟩ := x.isOpen.exists_within (lt_min z pos)
    obtain ⟨δ, t, d⟩ := ((eventually_triangle e w x.isOpen).and self_mem_nhdsWithin).exists
    refine (FactorDiagonalFamily.eventually_le d).mono fun i thin n => ?_
    have d := k.diagonal i
    have r : 0 < 1 - rk ((k.F n).K (k.α i)) := pos_of_mul_pos_right (by simp [mul_sub, (k.F n).rk_K d.thin.1, d.mass_pos, (k.F n).width_pos]) (k.F n).width_pos.le
    filter_upwards [t.excMod_le ⟨w.profile, w.continuous⟩ x.1 (by linarith [min_le_right ε (mass ψ)]) (d.mono thin) (k.F n) (mul_pos z r), Curve.fine] with y h fine
    have := GaussianFoundations.Boxes.excMod_sub_le (fine.regular w.profile).integrable (fine.regular w.profile).nonneg (fine.regular x.1).integrable (y.graph_mono (w.le x.isOpen)) (y ((k.F n).K ψ)) ((k.F n).K (k.α i))
    rw [fine.integral_graph x.1.2.1, fine.integral_graph w.profile.2.1, ← mass, ← mass] at this
    linarith [mul_le_mul ((excess_mono₃ (le_top (a := y ((k.F n).K ψ))) (le_refl ((k.F n).K (k.α i)))).trans_eq (by simp [exc]))
      (show mass ψ - mass θ ≤ ε by linarith [min_le_left ε (mass ψ)]) (sub_nonneg.2 (mass_mono w.profile x.1 (w.le x.isOpen))) r.le]
  filter_upwards [van x pos, FactorDiagonalFamily.eventually_le z] with i u thin
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (mass ψ + mass (k.α i))] with n wide
  have d := k.diagonal i; have ρ := d.mass_pos; have w := k.width n; specialize u n
  obtain ⟨N, unit⟩ : ∃ N : ℕ, N * mass (k.α i) = n + 1 := let ⟨N, h⟩ := k.unit i; ⟨(n + 1) * N, by simp [mul_assoc, h]⟩
  generalize k.F n = G, k.α i = α at *
  replace wide : mass ψ + mass α ≤ G.width := by linarith
  have one {a : ℝ} (h : G.width * a = mass α) : N * a = 1 := by rwa [w, ← unit, mul_right_comm, mul_eq_right₀ ρ.ne'] at h
  have r := one (a := 1 - rk (G.K α)) (by rw [mul_sub, G.rk_K d.thin.1, max_eq_left (by linarith)]; ring)
  obtain ⟨Φ, c, iso⟩ := rich.exists_graphIso (Class.pow (κ := Fin N) _ (G.const_T (mass ψ))) (Class.pow _ (G.const_T (mass ψ + mass α))) (Class.bot _) (Class.top (ι := Unit) _)
    (pow_mono (G.T_mono (by linarith))) bot_le (by
      rw [rk_pow, rk_pow, Nat.card_fin, ← mul_sub, one (by rw [mul_sub, G.rk_T wide, G.rk_T (by linarith), max_eq_left pos.le, max_eq_left (by linarith)]; ring)]; simp)
  have rank : rk ((G.K ψ ⊓ G.T (mass ψ + mass α)).pow (Fin N)) = 1 := by rw [rk_pow, Nat.card_fin, one (by simp [G.rk_K_T x.1 wide, ρ.le])]
  have cut := pow_inf (κ := Fin N) (G.K ψ) (G.T (mass ψ + mass α)) ▸ graphIso_cut (X := (G.K ψ).pow _) iso
    (by rw [← pow_inf, G.K_inf_T_eq_bot x.1 (by linarith) le_rfl, pow_bot]) (by rw [← pow_inf, rank]; simp)
  have alg := Class.inf _ (e.alg_of_const c) (Class.comap (f := .fst) _ (Class.pow _ (G.alg_K ψ)))
  generalize Φ ⊓ _ = Φ at cut alg
  have side : ∀ᶠ y : e.Point in e.generic, y.Fine ∧ ∃ X ≤ G.T (mass ψ + mass α), e.C X ∧ GraphIso (y Φ) ⊥ (X.pow _) ⊥ ⊤ ∧ (∀ u, G.K (Y.shift u α) ⊓ X = ⊥) ∧
      N * excMod (y.graph ψ) X (G.K α ⊓ G.T (mass ψ + mass α)) ≤ 2 * ε := by
    filter_upwards [u, Curve.fine, e.eventually_dom alg, e.eventually_dom (e.alg_of_const (G.const_T (mass ψ + mass α))), eventually_comap.1 G.val_K] with y u fine a t v
    obtain ⟨m, v : y _ = _⟩ := v ⟨y, fine⟩ rfl ψ x.1
    have iso := graphIso_val y.emb.toPHom a cut; have reg := fine.regular x.1
    rw [y.emb.map_pow (Class.inf _ m t), y.emb.map_inf m t, y.map_const (G.const_T _)] at iso
    refine ⟨fine, _, inf_le_right, Class.inf _ (y.const _) (G.const_T _), iso, fun u => ?_, ?_⟩
    · rw [inf_left_comm, ← inf_assoc, v]
      simpa [e.square.degree_graph _ x.1, G.width_pos.ne'] using G.rk_van_K (e.square.graph ⟨y, fine⟩ ψ) (d.thin.1.shift u) wide
    have := (integral_mono (integrable_excessUpToDepth _ _ reg.integrable) (integrable_excessUpToDepth _ _ reg.integrable) fun v =>
      (Crossings.clean_T G d.fin (by linarith) wide v).excTo_cut (y (G.K ψ)) _).trans u
    rw [excMod]; linear_combination (N : ℝ) * this + 2 * ε * r
  refine ⟨N, Φ, unit, alg, cut, side.mono fun o ⟨fine', X', l', c', a', o', v'⟩ => ⟨⟨X', c', a', o'⟩, side.mono fun y ⟨fine, X, l, c, a, o, v⟩ => ?_⟩⟩
  have dv {y : e.Point} (fine : y.Fine) : Motives.GaloisCurveConstruction.Divisible (y.graph ψ) := fun s p => y.graph_smul s ▸ (fine.regular (x.1.smul p)).imp fun _ h => h.2
  have deg {y : e.Point} (fine : y.Fine) : ∫ v, y.graph ψ v = mass ψ := fine.integral_graph x.1.2.1
  have onto {X Ψ} (a : GraphIso (κ := Unit) Ψ ⊥ (Lin.Sub.pow (Fin N) X) ⊥ ⊤) (o : ∀ u, G.K (Y.shift u α) ⊓ X = ⊥) : exc (X.pow (Fin N)) ((G.K α).pow _) = 1 := by
    rw [excess_eq_rank_sub_rank_inf₂, ← pow_inf, inf_comm, show G.K α ⊓ X = ⊥ by simpa using o 1]; simpa using a.rk_sub
  have same := (deg fine).trans (deg fine').symm; have bdl := Class.inf _ (G.bundle_kernel_of_finite d.fin) (e.C.bundle_of_constant (G.const_T (mass ψ + mass α))); have p := rk_pow (ι := Fin N) (G.K α)
  obtain ⟨b, tw⟩ := twist_ratio (dv fine) (dv fine') same (Class.pow _ bdl) (e.C.neutral (Curve.Point.const _ Φ)) (e.C.neutral (Curve.Point.const _ Φ)) (pow_mono inf_le_left)
    ((le_inf inf_le_right (inf_le_left.trans (sup_le (a.source.trans_le (pow_mono l)) (a'.source.trans_le (pow_mono l'))))).trans_eq (pow_inf ..).symm)
  replace o := onto a o; replace o' := onto a' o'
  rw [a.source, a'.source, o, deg fine, ht_pow bdl, excMod_pow (e.C.bundle_of_constant c) bdl, excMod_pow (e.C.bundle_of_constant c') bdl, Nat.card_fin] at tw; rw [exc] at o o'; rw [Nat.card_fin] at p
  refine ⟨by refine nearIso_ratio a a' ?_ ?_ ?_ <;> rw [Nat.card_fin] <;> linarith, b, (fine.integrable_graph x.1.2).sub (fine'.integrable_graph x.1.2), _, _, dv fine, dv fine', same, ?_⟩
  have h := G.ht_K_T d.fin (by linarith) wide
  rw [w, ← unit, d.comass] at h
  replace h : N * ht (G.K α ⊓ G.T (mass ψ + mass α)) ≤ mass ψ + ε := le_of_mul_le_mul_left (by linarith [(d.mono thin).E_le]) ρ
  simp only [Pi.sub_apply, sub_self, abs_zero, integral_zero]; linarith

end FormsAsCovers.Summit.Prime
