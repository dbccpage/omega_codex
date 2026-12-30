import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Liouville
import Gln.GaussianModel.AllRanks.Units.SmoothCells
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
open FunField
open scoped Pointwise
variable {E L : Type} [VField E] [VField L] {n : ℕ} [NeZero n] {B Q : Set (V n)}

omit [NeZero n] in
theorem isCompact_sub (b : IsCompact B) (q : IsCompact Q) : IsCompact (B - Q) := by simpa only [sub_eq_add_neg] using b.add q.neg

theorem exists_room (b : IsCompact B) : ∃ K, IsCompact K ∧ B - B ⊆ K ∧ (∀ u, Ball.gauge n u ≠ 0 → u ∈ K) ∧ (interior K \ {0}).Nonempty := by
  obtain ⟨u, z⟩ := exists_ne (0 : V n)
  obtain ⟨K, c, s⟩ := exists_compact_superset (((isCompact_sub b b).union (Ball.gauge n).2).insert u)
  exact ⟨K, c, fun _ m => interior_subset (s (.inr (.inl m))), fun _ m => interior_subset (s (.inr (.inr (subset_tsupport _ m)))), u, s (.inl rfl), z⟩

theorem origin_K {A : Maass.Curve (lin E) (FarGroup n) (FarGroup n)} {F : FunField (lin L) (FarGroup n)} [F.Line] {e : A.Ext F.curve} {j : E →ᵥ L} {T} (z : e.pt 1 = 0)
    (m : T ∈ A.frames) (t : e.frame T ∈ F.var.frames) (he : ∀ X : (lin E).Sub Unit, e.emb X = F.emb (linEmb j.toOpHom X)) (ψ) :
    (F.point 0).K (e.frame T) ψ = linEmb j.toOpHom (T.K ψ) := by
  rw [← F.emb.eq_iff, emb_origin t, ← z, e.K_about m, he, show ψ.about (1 : FarGroup n) = ψ by ext; simp]

theorem schwarzClaim (α₀ : Profile (FarGroup n)) : SchwarzClaim α₀ := fun ε pε => by
  obtain ⟨δ, q, le, half⟩ : ∃ δ > 0, δ ≤ ε / 6 ∧ δ ≤ 1 / 2 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨C, pC, shapes⟩ := exists_shapes α₀ q half
  refine ⟨max (32 * C ^ 2 / δ) (2 * C * (32 * C / δ + 1)), fun α sim B b => ?_⟩
  by_cases p : 0 < α.mass
  swap; exact ⟨B, b, fun _ _ _ J => (p J.pos).elim⟩
  obtain ⟨S⟩ := shapes α sim p
  obtain ⟨K, cK, sub, gauge, room⟩ := exists_room (b.add S.compact)
  refine ⟨K, cK, fun E _ W J c ⟨L, _, _, j, F, _, _, e, z, fr, he, green⟩ η pη u ⟨s, f, stab, sparse, long⟩ => ?_⟩
  have : Fact (0 < η) := ⟨pη⟩
  obtain ⟨d⟩ := exists_disc (X := F.Space) (τ := max (32 * C ^ 2 / δ) (2 * C * (32 * C / δ + 1)) * η) cK gauge room (by rwa [Sparse, green] at sparse) (by positivity)
  obtain ⟨E', _, y, ey⟩ := d.e.exists_point
  have t := fr _ J.mem
  have few := schwarz (η := η) t p S (by rw [e.width_eq J.mem, J.width]; exact J.wide) q (by linarith) d ey sub pC (by grw [← le_max_left]; apply le_of_eq; field)
  simp only [e.width_eq J.mem, e.unit_eq J.mem, J.width, origin_K z J.mem t he] at few
  have pW := J.width_pos
  refine (few.union (few.shift u) (by positivity) (by positivity)).mono le_rfl (by grw [← le_max_right]; linarith) fun a bad => not_and_or.1 fun ⟨one, two⟩ => bad fun Λ l => ?_
  have int : 0 ≤ v (j Λ) := by simpa using l.int
  have same : (plus y (a + u)).space = (plus y a).space := by
    rw [plus_space, plus_space, ey]
    exact (congrArg (· + d.e) ((Ball.tor (X := F.Space)).map_add a u)).trans ((add_assoc ..).trans (congrArg _ (d.period (green ▸ long) (green ▸ stab))))
  replace same := congrArg (·.lenQuot η ((e.frame J.frame).K (α.about F.var.pt)) (.mk _ int) / η) same
  simp only [VPoint.lenQuot_space, plus_pt t] at same
  have a₁ := same.ge.trans (two (y.hom (j Λ)) ⟨by simpa using l.int, by simpa using! (linEmb y.hom.toOpHom).mono ((linEmb j.toOpHom).mono l.le)⟩)
  have a₂ := (one.symm (by rw [← origin_K z J.mem t he]; simp [VPoint.rk_K])).le (Λ := y.hom (j Λ)) (by simpa using l.int)
  rw [length_map, length_map] at a₂
  exact (a₂.trans (add_le_add a₁ le_rfl)).trans (by rw [← Jets.unit]; nlinarith [J.unit_pos])

theorem liouvilleClaim (α₀ : Profile (FarGroup n)) : LiouvilleClaim α₀ := fun ε pε => by
  obtain ⟨δ, q, le, half⟩ : ∃ δ > 0, δ ≤ ε / 14 ∧ δ ≤ 1 / 2 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨C, pC, shapes⟩ := exists_shapes α₀ q half
  refine ⟨2 * (C * (32 * C / δ + 1) + 64 * C ^ 4 / δ ^ 2), by positivity, fun α sim W B b => ?_⟩
  by_cases p : 0 < α.mass
  swap; exact .of_forall fun _ _ _ J => (p J.pos).elim
  obtain ⟨S⟩ := shapes α sim p
  obtain ⟨K, cK, sub, gauge, room⟩ := exists_room (b.add S.compact)
  obtain ⟨H, pH, small⟩ := exists_pos_mul_lt (a := (δ * α.mass / C) ^ 2) (by positivity) (64 * W)
  obtain ⟨ψ, nonneg, test, below, close⟩ : ∃ ψ : Ball.CompactlySupportedFunctions n, ψ.Nonneg ∧ Test.IsTest ψ ∧ (∀ u, ψ u ≤ S.φ u) ∧ (∫ u, S.φ u) - ∫ u, ψ u ≤ δ * α.mass / C / 4 := by
    obtain ⟨β, l, t, m⟩ := Grand.Jets.exists_smooth_below (n := n) (ε := δ * α.mass / C / 4) (.ofFun (G := FarGroup n) S.φ (S.range · |>.1) S.φ.1.2 S.φ.2) (by positivity)
    rw [mass_eq, mass_eq β] at m
    exact ⟨⟨⟨fun u => β (Grand.shift u), by fun_prop⟩, β.hasCompactSupport⟩, β.nonneg, t, Maass.Divisor.le_def.1 l, sub_le_comm.1 m.le⟩
  refine mem_of_superset (mem_generate_of_mem ⟨K, ψ, H, cK, nonneg, test, pH, rfl⟩) ?_
  rintro ⟨c, η⟩ ⟨pη, f, sparse, late⟩ E _ J ⟨L, _, _, j, F, _, _, e, z, fr, he, green⟩
  dsimp only at pη sparse late green ⊢
  have : Fact (0 < η) := ⟨pη⟩
  have pW := J.width_pos
  obtain ⟨d⟩ := exists_disc (X := F.Space) (τ := 32 * C ^ 2 * η / δ) cK gauge room (by rwa [Sparse, green] at sparse) (by positivity)
  obtain ⟨E', _, y, ey⟩ := d.e.exists_point
  set M := C * ((32 * C / δ + 1) * W)
  have pM : 0 ≤ M := by positivity
  have comes (I : Jets E α W) (m : I.frame ∈ J.line.frames) (x : V n) {R' : Set Site} (c : R'.Countable) (o : Disjoint I.frame.sites R') :
      ∃ R, R.Countable ∧ Disjoint R R' ∧ Comes η 1 M W B y S j R I.N (fun a => I.K (a + x)) I.unit := by
    have t := fr _ m
    have w := (e.width_eq m).trans I.width
    have u : (e.frame I.frame).unit * α.mass = I.unit := by rw [e.unit_eq m]; rfl
    have l : α.mass ≤ W := by linarith [I.wide]
    have two (a : V n) : (α.about (shift x)).about (shift a) = α.about (shift (a + x)) := by rw [Maass.Divisor.about_about, smul_eq_mul, shift_mul, add_comm]
    have top : (e.frame I.frame).K 0 = F.emb (linEmb j.toOpHom I.N) := by simpa [he, Jets.N] using e.K_about m 0 1
    refine exists_comes (A := (e.frame I.frame).K ((α.about (shift x)).about F.var.pt)) I.frame.countable c o (e.sites_eq m ▸ Maass.Frame.on_K ..) I.on_N (fun _ => I.on_K _)
      (F.var.subbundle_kernel t _) (top ▸ Maass.Frame.K_le ..) ?_ (fun a => by rw [plus_pt t, origin_K z m t he, two]; rfl) zero_le_one ?_ (fun a b h => .of_excess_le₂ ?_) ?_
    · rw [Maass.Frame.rk_K_of_le _ (by simpa [w]), I.rk_N, ← u, w, e.unit_eq m]; simp [mul_sub]
    · rw [F.var.ht_K t, w, Maass.Divisor.mass_about, max_eq_left (sub_nonneg.2 l)]; nlinarith [I.unit_pos]
    · rw [plus_pt t, plus_pt t, two, two, add_right_comm]
      exact (excess_shift_le_drift y p (l.trans w.ge) ..).trans (by rw [u]; nlinarith [S.near b h, I.unit_pos])
    simpa only [plus_pt t, two, one_mul, u, w, mem_ofPred] using (schwarz (η := η) t p S (I.wide.trans w.ge) q (by linarith) d ey sub pC (by apply le_of_eq; field)).shift x
  have even {k R N X κ Λ} (h : Comes η k M W B y S j R N X κ) (two : k ≤ 2) (l : IsLattice N Λ) :
      ∃ m, TranslateVolumeLe B (2 * (C * (32 * C / δ + 1) + 64 * C ^ 4 / δ ^ 2) * W) {a | ε * κ < |length η (X a) Λ - m|} := by
    obtain ⟨A, -, s, rfl, h⟩ := h
    have calm (g) (m : g ∈ F.laplacian.D) (norm : ‖g‖ ≤ η) (deg : ‖F.laplacian.Δ g‖ ≤ 2 * (k * W)) (a : V n) :
        |bumpMean (X := F.Space) f S.φ a g - bumpMean (X := F.Space) f S.φ 0 g| ≤ δ * η * (α.mass / C) := by
      have near (a : V n) := abs_le.1 ((bumpMean_near (X := F.Space) below f a g).trans (mul_le_mul close norm (norm_nonneg _) (by positivity)))
      have sq : _ ≤ F.laplacian.Δ g g * (4 * (H * η)) := bumpMean_sub (X := F.Space) (f := f) (φ := ψ) (green ▸ late) m a
      grw [(le_abs_self _).trans ((F.laplacian.Δ g).le_of_opNorm_le_of_le deg norm), two] at sq
      have := abs_le_of_sq_le_sq' (b := δ * η * (α.mass / C) / 2) (sq.trans (by linear_combination η ^ 2 / 4 * small)) (by positivity)
      exact abs_le.2 ⟨by linear_combination this.1 + (near a).1 + (near 0).2, by linear_combination this.2 + (near a).2 + (near 0).1⟩
    refine (s.even d ey sub p q pC pM pW.le calm (.mk (j Λ) (by simpa using l.int))).imp fun m few => few.mono le_rfl (by grw [two]; apply le_of_eq; simp only [M]; field) fun a i => ?_
    obtain ⟨-, Y, -, e, same⟩ := h a
    replace same := same ⊥ Λ (Class.bot _) l.le
    simp only [sup_bot_eq] at same
    change _ < |length η _ (j Λ) - m|
    rw [e, length_map, same]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) (sub_nonneg.2 (rk_le_one A))) i
  refine ⟨fun Z Λ o l => ?_, fun J' line dis Z Λ o l x => ?_⟩
  all_goals obtain ⟨T, out, cT, o⟩ := (on_iff_lies.1 o).exists_countable; rw [subset_compl_iff_disjoint_left] at out
  · obtain ⟨R, cR, dR, h⟩ := comes J J.mem 0 cT out
    obtain ⟨R', -, dZ, k⟩ := comes_const η M W B y S j cR (on_iff_lies.2 (o.mono dR.subset_compl_left))
    obtain ⟨m, few⟩ := even (h.mul k dZ.symm pM) (by norm_num) l
    refine ⟨m / J.unit, few.sub fun a i => ?_⟩
    rw [mem_ofPred, Jets.share, ← sub_div, abs_div, abs_of_pos J.unit_pos, lt_div_iff₀ J.unit_pos] at i
    simp; linarith
  rw [disjoint_union_left] at out
  obtain ⟨R, cR, dR, h⟩ := comes J J.mem 0 (cT.union J'.frame.countable) (out.1.union_right dis)
  rw [disjoint_union_right] at dR
  obtain ⟨R', cR', dR', h'⟩ := comes J' (line ▸ J'.mem) x (cT.union cR) (out.2.union_right dR.2.symm)
  rw [disjoint_union_right] at dR'
  obtain ⟨_, -, dZ, k⟩ := comes_const η M W B y S j (cR.union cR') (on_iff_lies.2 (o.mono (dR.1.union_left dR'.1).subset_compl_left))
  obtain ⟨m, few⟩ := even ((h.mul h' dR'.2.symm pM).mul k dZ.symm pM) (by norm_num) l
  have pos := mul_pos J.unit_pos J'.unit_pos
  refine ⟨m / (J.unit * J'.unit), few.sub fun a i => ?_⟩
  rw [mem_ofPred, Jets.share₂, ← sub_div, abs_div, abs_of_pos pos, lt_div_iff₀ pos] at i
  simp; linarith

end FormsAsCovers.Blur.Curves
