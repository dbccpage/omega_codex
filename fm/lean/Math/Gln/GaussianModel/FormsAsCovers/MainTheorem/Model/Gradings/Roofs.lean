import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Gradings.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.Main

noncomputable section
namespace FormsAsCovers.Summit.Products

section
open Roofs
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Model.Over Transport.Seeds
open Transport (Ultra IsCompanion IsSpare)
open Rate.Seed (dim dim_mono dim_map dim_nonneg dim_map_le dim_le_add)
variable {P T ι κ : Type} [Divisors P] {d n₀ R : ℕ} {X : Summit.Model P d} {Y₀ Y : X.Over} {H : (convex P).Convex} {M₀ : Y₀.Mod H} {M : Y.Mod H} {𝒱 : Ultrafilter T}
  {δ η m r : ℝ}

variable (n₀) in
set_option maxHeartbeats 2000000 in
theorem exists_narrow_sliceHasRoof (spare : Transport.IsHardWithSpares X) (e I : ℕ) (pos : 0 < η) : ∃ ε > 0, 3 * ε ≤ η ∧ ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∃ τ ∈ Set.Ioc 0 (θ / 2), ∀ K : ℕ, ∃ R : ℕ, ∃ B ≥ (2 * R : ℝ),
    ∀ ⦃H : (convex P).Convex⦄ ⦃h Q f : Deg H⦄ ⦃φ⦄, Degrees X n₀ e h Q f φ → Cv (θ • h - B • f) → ∀ ⦃Y : X.Over⦄ ⦃E : Y.Sheaf H⦄ ⦃M : Y.Mod H⦄, IsNice E M → ∀ m > 0,
    IsSlim E.M h θ m (ε * m) → ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (D : Diagram ι κ M) a, D.Fits a → Fintype.card ι ≤ I → Fintype.card κ ≤ K →
    (∀ i, Cv (a i - θ • h) ∧ Cv (h - a i)) → ∃ (Y' : X.Over) (E' : Y'.Sheaf H) (I : Type) (𝒰 : Ultrafilter I) (L : Ultra n₀ 𝒰 M E'.M)
      (G : Narrow L D a φ R (τ • Q) (R • f) (η * m)), E'.IsLike E ∧ G.r * X.vol Q ≤ B * m := by
  classical
  have := spare.hard
  obtain ⟨ζ, ζ0, lt⟩ := exists_between (show 0 < min (1 / 4) (η / (168 * (I + 1))) by positivity)
  rw [lt_min_iff, lt_div_iff₀ (b := η) (by positivity)] at lt
  obtain ⟨ε, ε0, εζ, σ, σ0, i, moves⟩ := exists_onMoves X ζ0
  obtain ⟨r, slim⟩ := exists_narrow_inv_smul n₀ X e
  obtain ⟨g, lim⟩ := (spare.spare n₀ r i).hasLimits
  obtain ⟨c, moves⟩ := moves g
  have large {x : ℝ} (p : 0 < x) (y : ℝ) : ∀ᶠ k : ℕ in atTop, y ≤ x * k := (tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop y
  have small (c : ℝ) {y : ℝ} (p : 0 < y) := (tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const p
  obtain ⟨C, hC⟩ := (large (x := ε * ζ / 2) (by positivity) 10).exists
  have εζ' : ε * ζ / 2 ≤ ζ := by nlinarith
  have Iζ := mul_nonneg I.cast_nonneg ζ0.le
  refine ⟨ε * ζ / 6, by positivity, by linarith, fun θ ⟨θ0, θ1⟩ => ?_⟩
  obtain ⟨N, N0, eN, CN⟩ := ((eventually_gt_atTop 0).and ((large σ0 e).and (small (C + 4) (y := θ / 8) (by positivity)))).exists
  have τ0 : 0 < (N : ℝ)⁻¹ := by positivity
  rw [div_eq_mul_inv] at CN
  refine ⟨(N : ℝ)⁻¹, ⟨τ0, by linarith [mul_nonneg C.cast_nonneg τ0.le]⟩, fun K => ?_⟩
  obtain ⟨ℓ, two, Kℓ, ℓζ⟩ := ((eventually_ge_atTop 2).and ((eventually_ge_atTop K).and (small K ζ0))).exists
  obtain ⟨R, eR⟩ : ∃ R, 2 ^ ℓ ^ c = R := ⟨_, rfl⟩
  have extra : 0 < (ζ * (N : ℝ)⁻¹ ^ d)⁻¹ := by positivity
  refine ⟨R, 4 * (C * R + R) + (ζ * (N : ℝ)⁻¹ ^ d)⁻¹, by nlinarith [R.cast_nonneg (α := ℝ), C.cast_nonneg (α := ℝ)], ?_⟩
  intro H h Q f φ k fast Y E M nice m m0 thin ι κ _ _ D a fits nodes links rows
  obtain ⟨V, pV, V0, eV, slim⟩ := slim k σ0 N0 eN
  obtain ⟨x, x0, (am : Cv (h - x • (convex P).polar H))⟩ := k.ample
  have cQ := k.poly.cv
  have ch : Cv h := (Cv.add k.le cQ).is
  have cf := k.cv
  let γ : Deg H := ⟨_, k.chart⟩
  have cγ : Cv γ := X.isConvex (X.chart n₀).polytope
  obtain ⟨n, ⟨pD, edges, slim⟩, n0, -, (tiny : Cv _)⟩ := (slim.and ((eventually_gt_atTop 0).and ((tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually
    (Model.eventually_slight γ (δ := θ / 8 * x / (C + 4)) (by positivity))))).exists
  obtain ⟨w, ew⟩ : ∃ w, (N : ℝ)⁻¹ • Q + (n : ℝ)⁻¹ • γ = w := ⟨_, rfl⟩
  have eD : (V + (n : ℝ)⁻¹ • (X.chart n₀).H) ∘ X.val n₀ = w := by rw [← ew, Pi.add_comp, eV]; rfl
  have gap : 0 ≤ ((n : ℝ)⁻¹ • γ).1 := fun _ => mul_nonneg (by simp) ((X.chart n₀).variety.H_nonneg _)
  have big : X.IsBig ((N : ℝ)⁻¹ • Q).1 := Model.IsBig.smul ⟨cQ, k.nonneg, k.pos⟩ τ0
  have f0 : 0 ≤ f.1 := fun p => (le_max_left ..).trans (k.fibre p).ge
  have cw : Cv w := ew ▸ (cQ.smul _ τ0.le).add (cγ.smul (n : ℝ)⁻¹)
  obtain ⟨deg, ed⟩ : ∃ deg : ℕ × ℕ →+ Deg H, ∀ q, deg q = q.1 • w + q.2 • f := ⟨(multiplesHom _ w).coprod (multiplesHom _ f), fun _ => rfl⟩
  have cd q : Cv (deg q) := ed q ▸ (cw.nsmul _).add (cf.nsmul _)
  have top : Cv ((θ / 2) • h - deg (C + 4, C * R + R)) := ((((Cv.smul k.le (θ / 8)).add (cQ.smul (θ / 8 - (C + 4) * (N : ℝ)⁻¹))).add ((am.smul (θ / 8)).add (tiny.smul (C + 4)))).add
    ((fast.smul (1 / 4)).add (cf.smul ((ζ * (N : ℝ)⁻¹ ^ d)⁻¹ / 4)))).is (by
      simp only [ed, ← ew, Function.comp]; generalize (ζ * (N : ℝ)⁻¹ ^ d)⁻¹ = y; match_scalars <;> field_simp <;> ring)
  let S (u : Deg H) := Cv u ∧ Cv (deg (C + 4, C * R + R) - u)
  have sm {q} (l : q ≤ (C + 4, C * R + R)) : S (deg q) := let ⟨u, e⟩ := exists_add_of_le l; ⟨cd q, (cd u).is (by rw [e, map_add]; abel)⟩
  have step {u} (s : S u) : Cv u ∧ Cv ((θ / 2) • h - u) := ⟨s.1, (top.add s.2).is⟩
  have row {a b u v} (p : Cv (a - θ • h) ∧ Cv (h - a)) (s : S u) (t : S v) (e : a - v + u = b) : Cv b ∧ Cv (2 • h - b) := e ▸
    ⟨(((p.1.add (ch.smul (θ / 2))).add (step t).2).add s.1).is, (((p.2.add (ch.smul (1 - θ / 2))).add (step s).2).add t.1).is⟩
  have sm' (α β : ℝ) (l : ℕ) (p : 0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧ l ≤ R) {u} (e : α • (N : ℝ)⁻¹ • Q + β • (n : ℝ)⁻¹ • γ + l • f = u) : S u := e ▸
    ⟨(((cQ.smul _ τ0.le).smul α p.1).add ((cγ.smul (n : ℝ)⁻¹).smul β p.2.2.1)).add (cf.nsmul l), (((sm (q := (1, l)) (by simp; omega)).2.add
      ((cQ.smul _ τ0.le).smul (1 - α))).add ((cγ.smul (n : ℝ)⁻¹).smul (1 - β))).is (by simp only [ed (1, l), ← ew]; module)⟩
  have s₀ : S 0 := sm' 0 0 0 (by simp) (by module)
  have s₁ : S ((N : ℝ)⁻¹ • Q) := sm' 1 0 0 (by simp) (by module)
  have := E.plain.space
  replace thin {Y' : X.Over} {M' : Y'.Mod H} (nice : IsNice E M') : IsSlim M' h (θ / 2) m (ε * ζ / 2 * m) := by
    have := nice.plain.space
    convert thin.like k.ample θ0 nice.size nice.kernels using 1; ring
  obtain ⟨_, A, L, same, off, odd, away⟩ := exists_moved n₀ nice.plain
  replace nice := nice.multiple L same odd
  have half : (V + (2 * n : ℝ)⁻¹ • (X.chart n₀).H) + (2 * n : ℝ)⁻¹ • (X.chart n₀).H = V + (n : ℝ)⁻¹ • (X.chart n₀).H := by module
  obtain ⟨Y', M', _, 𝒰, L', B, inherits, good, spans⟩ := lim k.big (length_obj_ne_top_of_isLat A.module) nice.thick pV pD V0 (2 * n : ℝ)⁻¹ (by positivity) le_rfl half.le _
    fun A comp rays => moves Y comp rays edges (slim A comp) (absorbs_of A ⟨(2 * n : ℝ)⁻¹, by positivity, le_sub_iff_add_le'.2 half.le⟩) ℓ two R eR.le
  rw [eD] at good spans; rw [eR] at good; rw [eV] at spans
  let node (i : ι) := (Fintype.equivFin ι i).1
  obtain ⟨base, eb, all⟩ : ∃ base : ℕ → Deg H, (∀ i, base (node i) = a i) ∧ ∀ i, Cv (base i - θ • h) ∧ Cv (h - base i) :=
    ⟨node.extend a fun _ => h, (Fin.val_injective.comp (Equiv.injective _)).extend_apply _ _, fun i => by
      rw [Function.extend_def]; split; exacts [rows _, ⟨(ch.smul (1 - θ)).is, Cv.zero.is⟩]⟩
  have hφ p : X.val n₀ p φ ≤ f.1 p := (le_max_right ..).trans (k.fibre p).ge
  have := inherits.space
  obtain ⟨p⟩ := nonempty_limit (C := L) (D := D) (a := a) (b := (a · + w + R • f)) (η := 12 * ((I + 1) * (ζ * m))) spans
    (Y'.sec_le (ew ▸ le_add_of_nonneg_right gap)) (fun i => (congrArg Subtype.val (by abel)).le) (k.le_unit (R := R)) inherits.dim <| good.mono fun q good => by
      have := nonempty_matched (I := I) (C := C) (φ := φ) (B := B q) off odd (base · - deg (C, C * R)) deg
        (fun q => ed q ▸ add_nonneg (nsmul_nonneg (show 0 ≤ w.1 from ew ▸ add_nonneg big.2 gap) q.1) (nsmul_nonneg f0 q.2)) L away D (node := node)
        (fun i => (Fin.is_lt _).le.trans nodes) (fun j => by rw [eb, eb, ← fits.eq]; abel) (eR ▸ Nat.le_self_pow (by positivity) 2) m0 ζ0 lt.1.le εζ (by linarith) hC
        ⟨links.trans Kℓ, by grw [links, mul_one_div, ℓζ]⟩ (cd _) (fun q l => (row (all _) (sm l.2) (sm (by simp)) rfl).elim (thin nice).size)
        (fun i _ q δ l s mem u => (thin nice).loss (row (all _) (sm (le_self_add.trans l)) (sm (by simp)) rfl) (step (sm (le_add_self.trans l))) mem u (by rw [map_add, add_assoc]))
        (by simpa [ed] using hφ) (by simpa only [ed, one_smul, zero_smul, add_zero] using good)
      rwa [show (fun i => base (node i) - deg (C, C * R) + deg (C, C * R)) = a by simp [eb],
        show (fun i => base (node i) - deg (C, C * R) + deg (C + 1, C * R + R)) = (a · + w + R • f) from funext fun i => by simp only [eb, ed]; module] at this
  replace nice := nice.inherits L' inherits
  have le : ε * ζ / 2 * m ≤ 12 * ((I + 1) * (ζ * m)) := by nlinarith
  have r₀ i := row (b := a i) (rows i) s₀ s₀ (by abel)
  have r₁ i := row (b := (N : ℝ)⁻¹ • Q + a i) (rows i) s₁ s₀ (by abel)
  have vol := big.pos
  obtain ⟨Y'', E', J, 𝒱, L'', G, like, rank⟩ := p.exists_narrow (r := m / (ζ * X.vol ((N : ℝ)⁻¹ • Q).1)) (η := η * m) fits nice k.big big (k.le_unit (R := R))
    (fun i => gap.trans_eq (congrArg Subtype.val (by rw [← ew]; abel))) (r₀ · |>.1) (fun i => ⟨(r₀ i).elim (thin nice).size, (r₁ i).elim (thin nice).size⟩)
    (fun i s mem u => ((thin nice).loss (r₀ i) (step s₁) mem u (add_comm ..)).trans le)
    (fun i => ((thin nice).loss (v := R • f) (r₁ i) (step (sm' 0 0 R (by simp) (by module))) (Y'.all.one (nsmul_nonneg f0 R)) isUnit_one rfl).trans le)
    (fun i => ((thin nice).loss (row (rows i) (sm' 1 0 R (by simp) rfl) s₀ (by module)) (step (sm' 0 1 0 (by simp) (by module))) (Y'.all.one gap) isUnit_one
      (v := (n : ℝ)⁻¹ • γ) (by rw [← ew]; abel)).trans le) (by positivity) (by positivity) (by
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ vol.ne']; field_simp; nlinarith [I.cast_nonneg (α := ℝ)]) (by nlinarith)
  refine ⟨Y'', E', J, 𝒱, L'', G, like, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) m0.le)⟩
  have := k.pos
  rw [rank, Submodule.coe_smul, X.vol_smul cQ τ0.le]; field_simp

end

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Model.Over Transport.Seeds
open Transport (Ultra IsSpare)
open Rate.Seed (dim dim_mono)
open Tests.Filtration (of_one)
variable {P I ι : Type} [Divisors P] {d n₀ R : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M' : Y'.Mod H}

open Roofs in
set_option maxHeartbeats 2000000 in
theorem hasRoofs_of_sliceHasRoof (spare : Transport.IsHardWithSpares X) (n₀) : HasRoofs X n₀ := fun e η η0 => by
  classical
  obtain ⟨ζ, ζ0, rfl⟩ : ∃ ζ > 0, (3 * (d + 1) + (d + 1) ^ (e * d + 1)) * ζ = η := ⟨η / (3 * (d + 1) + (d + 1) ^ (e * d + 1)), by positivity, by field_simp⟩
  obtain ⟨ε, ε0, εζ, main⟩ := exists_narrow_sliceHasRoof n₀ spare e (e * 2) ζ0
  refine ⟨ε, ε0, fun θ hθ => ?_⟩
  obtain ⟨τ, ⟨τ0, τθ⟩, main⟩ := main θ hθ
  obtain ⟨θ0, θ1⟩ := hθ
  obtain ⟨K, monomials⟩ := exists_monomials n₀ e X (τ := τ / (e + 1)) (by positivity)
  obtain ⟨R, B, RB, main⟩ := main (e * 2 + (e + e) * K)
  refine ⟨R, B, by linarith [R.cast_nonneg (α := ℝ)], fun H h Q f φ deg (fast : Cv _) Y E m m0 thin ι κ _ _ a k nodes links rows => ?_⟩
  obtain ⟨high, rows⟩ := forall_and.1 rows
  obtain ⟨N, π, ext, tidy⟩ := exists_tidy E
  obtain ⟨C, -⟩ := Extends.exists_copy (n₀ := n₀) ext tidy.iso
  have cQ := deg.poly.cv
  have ch : Cv h := (Cv.add deg.le cQ).is
  let l : ι ⊕ κ → Link n₀ N a e Q := Sum.elim (fun i => ⟨i, i, 0, 0, idle N, rfl, by rw [sub_zero]; exact deg.poly, (cQ.nsmul e).add .zero⟩) fun j => { k j with g := C.hom (k j).g }
  choose Φ few le gen using fun j => monomials (w := τ • Q) (l j).poly ((Cv.smul (l j).le (τ / (e + 1))).is (by match_scalars <;> field_simp; ring))
  let D : Diagram (ι × Bool) (ι × Bool ⊕ Σ j, Φ j) N := ⟨Sum.elim id fun j => ((l j.1).src, false), Sum.elim id fun j => ((l j.1).tgt, true),
    Sum.elim 0 fun j => Q - (l j.1).shift + (l j.1).t, Sum.rec (fun _ => .ofHom (idle N)) fun j => scaled (.ofHom (l j.1).g) j.2.1 _⟩
  obtain ⟨Y', E', _, _, L, G, like, rank⟩ := main deg fast (isNice tidy) m m0 thin D (fun i => cond i.2 (a i.1 + Q) (a i.1))
    ⟨Sum.rec (fun _ => add_zero _) fun j => show a _ + (Q - _ + _) = a _ + Q from (add_left_comm ..).trans ((congrArg _ (l j.1).eq).trans (by dsimp only [D, Sum.elim]; abel)), fun i => ⟨.inl i, rfl, rfl, fun _ => shifted_ofHom_app_eq_id⟩⟩
    (by simpa) (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_coe]; grw [few]; simp; gcongr) fun ⟨i, c⟩ => by
      have low : Cv _ := (rows i).1
      cases c <;> dsimp only [cond]; exacts [⟨low, (Cv.add (rows i).2 cQ).is⟩, ⟨(low.add cQ).is, Cv.is (rows i).2⟩]
  let G' : Roof E'.M a R := { G.toRoof with u i := G.u (i, false) }
  refine ⟨Y', E', C.trans (.ofUltra L), G', like, rank, fun g c b => ?_, ?_⟩
  · rw [show ((C.trans (.ofUltra L)).hom g).app b = _ from Copy.ofUltra_app ..]; exact G.comm ..
  have := E.plain.space
  have := E'.plain.space
  replace thin := thin.like (M' := E'.M) deg.ample θ0 like.size like.kernels
  have ca i : Cv (a i) := (Cv.add (rows i).1 (ch.smul θ)).is
  have unit {b} (p : Cv b) (q : Cv (2 • h - b)) : loss E'.M b (b + R • f) 1 ≤ ζ * m := (thin.loss ⟨p, q⟩ ⟨deg.cv.nsmul R, ((fast.smul (1 / 2)).add (deg.cv.smul (B / 2 - R))).is⟩
    (Y'.all.one fun p => by simpa using deg.le_unit 0 R.zero_le p) isUnit_one rfl).trans (by nlinarith)
  let Z i b := back (⨅ l : Fin (R + 1), (G.W (i, true)).comap (G.move (τ • Q + (a i + Q)) _ (scalar Y' (l.1 • φ)) l)) (b + a i)
  have graph i {b} (w : b ∈ window θ Q) := defect_back (T := τ • Q + (a i + Q)) (a := b + a i) E'.regular G.toSeparatedConstantPair ((Cv.add w.1 (cQ.smul θ)).add (ca i)).is (deg.cv.nsmul R)
    (Cv.add w.2 (cQ.smul τ)).is deg.le_unit (unit ((cQ.smul τ).add ((ca i).add cQ)) ((Cv.add (rows i).2 deg.le).add (cQ.smul (1 - τ))).is) (G.graph (i, true))
  have fills i {b} (w : b ∈ window θ Q) c : Model.dim E'.M (b + a i) - dim ((G'.row i b).map (.proj c)) ⊥ ≤ (d + 1) ^ (e * d + 1) * (ζ * m) :=
    (corank_row (g := (e * d + 1 : ℝ)⁻¹ • (b - τ • Q)) (w := τ • Q) E'.regular G' i c (Cv.smul (Cv.add w.1 (cQ.smul (θ - τ))).is _ (by positivity))
      ((((ca i).add (((Cv.add (high i) w.2).add (cQ.smul τ)).nsmul d)).smul (e * d + 1 : ℝ)⁻¹).add (cQ.smul τ) |>.is (by match_scalars <;> field_simp <;> ring)) (e * d + 1)
      (by match_scalars <;> field_simp; ring)).trans (mul_le_mul_of_nonneg_left (sub_le_comm.1 (by exact G.fills (i, false) c)) (by positivity))
  have into j {b b'} (e : b + (l j).shift = b') : (G'.row (l j).src b).map (((shifted L (.ofHom (l j).g)).app _ _).compLeft Bool) ≤ Z (l j).tgt b' :=
    le_back G' _ (gen j G.F.regular) (fun φ m x h => (Submodule.mem_iInf _).2 fun n => by
      simp only [← shifted_scaled L _ (le j φ m) (add_right_comm (τ • Q) (a (l j).src) _)]; exact G.mem (.inr ⟨j, φ, m⟩) n n.is_le x h)
        (by rw [add_assoc, (l j).eq]; abel) (by rw [add_assoc, (l j).eq, ← e]; abel)
  have sub i b : G'.row i b ≤ Z i b := fun x m => into (.inl i) (add_zero b) ⟨x, m, funext fun c => by
    change L.lim (b + a i) (b + a i) (fun _ => ModuleCat.ofHom ((Shifted.ofHom (idle N)).app _ _)) (x c) = _
    rw [shifted_ofHom_app_eq_id]; exact congr($(L.id _) (x c))⟩
  have ζm := mul_pos ζ0 m0
  have dm := mul_nonneg d.cast_nonneg ζm.le
  have : 0 < (d + 1) ^ (e * d + 1) * (ζ * m) := by positivity
  refine fun b w => ⟨fun i => ⟨fun c => ?_, ?_, ?_⟩, fun j w' => ?_⟩
  · rw [← dim]; linarith [fills i w c]
  · have : defect (Z i b) ≤ _ := (graph i w).1
    rw [← dim]; linarith [le_defect (G'.row i b), defect_mono (sub i b)]
  · have : defect (G'.sum i φ f b) ≤ _ := (defect_mono (iSup_mono fun _ => Submodule.map_mono (sub i b))).trans (graph i w).2
    have near := unit (b := b + a i) ((Cv.add w.1 (cQ.smul θ)).add (ca i)).is ((Cv.add (rows i).2 w.2).add ch).is
    rw [← dim]; linarith [le_defect (G'.sum i φ f b), (abs_le.1 (Transport.Seeds.le_reach near).2.2).1]
  have one := into (.inr j) (b := b) rfl
  rw [shifted_ofHom L _ (by rw [add_assoc, Link.eq]; abel)] at one
  have two : defect (Z (k j).tgt _) ≤ _ := (graph (k j).tgt w').1
  refine (dim_mono one le_rfl).trans ((dim_eq_sub (sub (k j).tgt (b + (k j).shift))).trans_le ?_)
  linarith [le_defect (Z (k j).tgt (b + (k j).shift)), fills (k j).tgt w' true, Rate.Seed.dim_map_le (f := .proj true) (Y' := ⊥) bot_le (G'.row (k j).tgt (b + (k j).shift))]

end FormsAsCovers.Summit.Products
