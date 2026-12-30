import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.Atlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.TameScalarImages

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Slow
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.Diagonal FormsAsCovers.Blur.Image Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late norm_hom)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.True (IsScalar)
open scoped FormsAsCovers.Blur.True
open Ambient (self)
open Diagram (exists_atlas coker thin pair lat)
set_option maxHeartbeats 800000

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Setup L n} {k l j : ℕ} {r ε δ : ℝ≥0∞} {ζ : ℝ} {e t t' : ℚ}

theorem exists_ratio {X : Atlas c.R k l j} {𝓣} (h : X.Good c.Y 𝓣 ε) (me : e ∈ Set.Ioc 0 X.τ) (pζ : 0 ≤ ζ) (small : 8 * ε ≤ .ofReal ζ * c.Y.G (c.Y.Γ e) ⊥) (l : t ≤ X.τ) (y : consts c.R) :
    ∃ den num, (den ∈ (sections c.R).sec e ∧ num ∈ (sections c.R).sec (t + e - X.ω)) ∧ 1 - ζ ≤ ‖den‖ ∧ (∀ a b, Commute (X.C.E a b) den ∧ Commute (X.C.E a b) num) ∧
      X.C.L t * y * X.C.E 0 0 * den = X.C.E 0 0 * num := by
  have near := (c.Y.G.mono_left ((((self c.Y).holds (X.C.const 0 0).1 e).le _).trans (((self c.Y).holds y.2 e).le _))).trans (h.into (self_thick c.Y) (by simp) l me.2)
  obtain ⟨τ, ⟨mτ, -⟩, large, s, ms, eq⟩ := Diagonal.exists_narrow c.M.X.tower (t := fun _ => e) (r := ζ / (j + 1)) (x := X.C.L t * y * X.C.E 0 0) (g := fun _ : Unit => X.C.E 0 0)
    (D := fun _ _ => (t + e - X.ω : ℚ)) (fun _ => Rat.cast_pos.2 me.1) (by positivity) <| (Rk.anti_right iSup_const.ge).trans <| near.trans <| by
      grw [ENNReal.coe_one, mul_one, ← mul_div_assoc, small, div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul pζ, ← c.M.X.tower.Rk_Γ]; norm_cast
  obtain ⟨a, rank⟩ := exists_amplify (Variety.emb (UltraPower _ late) c.M.X.Lim) (fun _ => id) X.C.units (X.C.const 0 0).1 τ
  have sec {z D} (m : z ∈ (sections c.R).sec D) : amplify X.C.E 0 (z * Variety.emb _ c.M.X.Lim a) ∈ (sections c.R).sec D :=
    sum_mem fun _ _ => mul_const_mem (const_mul_mem (X.C.const ..).1 (mul_const_mem m ⟨a, rfl⟩)) (X.C.const ..).1
  have comm (z a b) : Commute (X.C.E a b) (amplify X.C.E 0 z) := (amplify_mul X.C.units ..).2.trans (amplify_mul X.C.units ..).1.symm
  refine ⟨_, _, ⟨sec mτ, sec (ms ()).1⟩, sub_le_comm.1 (rank.trans ?_), fun _ _ => ⟨comm .., comm ..⟩, ?_⟩
  · grw [← large, sub_sub_cancel, Fintype.card_fin, Nat.cast_succ, mul_div_cancel₀ _ (by positivity)]
  rw [mul_assoc, (amplify_mul X.C.units ..).2, (amplify_mul X.C.units ..).2]; simp only [← mul_assoc]; exact congrArg (· * _ * _) (eq.trans (Fintype.sum_unique _))

theorem nearly_keeps {R : Type} [OpField R] {S : Square L n} (y x : R →ₒ S.R) (poly : ∀ s, y s ∈ S.poly ∧ x s ∈ S.poly) {U θ η} {a σ q σ' q' : R} (h : S.Nearly U θ (3 * η) (y a - x a))
    (c : Commute σ' a) (one : ‖a * σ - q‖ ≤ η) (two : ‖a * σ' - q'‖ ≤ η) : S.Nearly U θ (3 * η + η + η) (x σ' * y q - x q' * y σ) := by
  convert (((h.mul_right (poly σ).1).sub (.of_norm ((y.rank_map _).trans_le one))).mul_left (poly σ').2).add ((Pair.Nearly.of_norm ((x.rank_map _).trans_le two)).mul_right (poly σ).1) using 1
  rw [← c.eq]; simp only [map_mul, map_sub]; noncomm_ring

theorem Diagram.eventually_chart (X : Diagram c.Q c.mem k l r ε) {m : ℝ≥0} {𝓓 𝓑 : Finset ℚ} {w τ : ℚ} {η : ℝ} {F : Set (Letter c.R)} (sub : F ⊆ (sections c.R).letters) (fin : F.Finite)
    (deg : ∀ p ∈ F, p.src ∈ 𝓓 ∧ p.tgt ∈ 𝓓) (pw : 0 ≤ w) (top : τ ≤ X.τ) (window : ↑𝓓 ⊆ Set.Icc w τ ∩ X.𝓣) (me : e ∈ Set.Ioc 0 X.τ) (pζ : 0 ≤ ζ) (fine : 3 * η + η + η ≤ X.η)
    (small : 8 * (ε + ε) ≤ .ofReal ζ * c.Y.G (c.Y.Γ e) ⊥) (le : 8 * m * (ε + ε) ≤ δ) (mem : ∀ s ∈ X.few, s ∈ (sections c.R).sec (X.ω - X.e))
    (slim : ∀ t ∈ 𝓓, ∀ s ∈ (sections c.R).sec e, 1 - ζ ≤ ‖s‖ → m * c.Y.G (c.Y.Γ t) (c.Y.im s (t - e : ℚ)) ≤ δ)
    (upper : ∀ t ∈ Set.Icc w τ, c.square.space₂.excess {(0, 1)} (.range fun i => ((X.eqs.deg i, X.eqs.deg' i), eqn c.Q c.mem (X.eqs.q i) (X.eqs.c i))) (t, X.ω) ≤ r * (c.Y.G (c.Y.Γ t) ⊥ + ε))
    (few : ∀ t ∈ Set.Icc w τ, c.square.space₂.excess {(0, 1)} ((.range fun s : X.few => (((0 : ℚ), (X.ω - X.e : ℚ)), coeff c.Q c.mem s)) ∪ deep c.square X.A X.θ) (t, X.ω) ≤ r * ε)
    (low : X.ω ≤ w) (gap : ∀ t ∈ 𝓓, ∀ a ∈ 𝓑, t + a ≤ X.T ∨ X.T + X.ω ≤ t + a) (swaps : ∀ a ∈ 𝓑, 0 ≤ a ∧ ∀ t T, X.ω ≤ t → t + a ≤ X.τ → T ∈ Set.Icc X.ω X.τ → ∀ i : Bool,
      letI f (i : Bool) : Gens c.square.R := {(((a : ℝ), (a : ℝ)), c.square.fst (cond i (c.Θ a) (origin c a)) * c.square.snd (cond i (origin c a) (c.Θ a)))}
      c.square.space₂.excess (f i) (f (!i) ∪ deep c.square X.A X.θ) ((t + a : ℚ), (T + a : ℚ)) ≤ r * ε) :
    ∀ᶠ μ in scaledLengthModels c.M.X, ∀ j : ℕ, .ofReal (μ.ν / c.M.X.tower.v) * r = (j + 1 : ℝ≥0∞)⁻¹ → ∃ C : Chart c.R j, (C.e = e ∧ ∀ p ∈ F, 1 - ζ ≤ ‖C.den p‖ ∧ C.Commutes p) ∧ ∀ ⦃Λ : Type⦄ [Ring Λ] (G : Gauge Λ) (A : Ambient c.R Λ),
      A.IsShort G c.Y m → letI δ := 23 * δ / (j + 1); (∀ t ∈ Set.Icc w τ, Mimics c X.toScheme C A G μ.π X.T m δ t ∧ ∀ a ∈ 𝓑, t + a ≤ τ → Matches c X.toScheme C A G μ.π X.T m δ 𝓓 a t) ∧
        (∀ a : c.R, c.square.Nearly X.U X.θ (3 * η) (c.square.fst (ev a : c.R) - c.square.snd (ev a : c.R)) → ∀ t ∈ Set.Icc w τ, ∀ t' ∈ Set.Icc w τ, Keeps c X.toScheme C A G μ.𝓡 μ.π δ η a t t') ∧
        ∀ Rel ≤ A.Γ, (∀ t a b, A.im (C.E a b) (Rel t) ≤ Rel t) → Lifts c X.toScheme C A G μ.π δ 𝓓 F Rel := by
  filter_upwards [X.eventually_fits, fin.eventually_all.2 fun p m => scaledLengthModels_ring (X := c.M.X) (Graded.eventually_mem (s := ev p.val) (Image.move_mem even (sub m))),
    𝓑.eventually_all.2 fun a m => scaledLengthModels_ring (X := c.M.X) (Graded.eventually_mem (c.Θ_mem (swaps a m).1))] with μ fits has theta j scale
  obtain ⟨φ, sub⟩ := exists_extension μ (X.sub · · |>.1) X.finite.countable
  obtain ⟨C, L, kills, chart, good, lies⟩ := exists_atlas fits sub scale
  let ϑ := powers c.M c.mem
  let Z (C : Chart c.R j) chart : Atlas c.R k l j := ⟨X.toScheme, C, ϑ, μ.𝓡, μ.π, X.T, X.τ, 7 * X.τ + 1, _, L, X.s, X.s', μ.is.isRep, fits.powers _, X.order, kills, chart⟩
  obtain ⟨_, _, _, _, _⟩ := X.order
  have ratio (p : Letter c.R) : ∃ den num, (den ∈ (sections c.R).sec e ∧ num ∈ (sections c.R).sec (p.tgt - p.src + e)) ∧ (p ∈ F → 1 - ζ ≤ ‖den‖ ∧
      (∀ a b, Commute (C.E a b) den ∧ Commute (C.E a b) num) ∧ C.L (p.tgt - (p.src - X.ω)) * letter (Z C chart) p * C.E 0 0 * den = C.E 0 0 * num) := by
    by_cases m : p ∈ F; swap; exact ⟨0, 0, by simp [m]⟩
    obtain ⟨den, num, a, b⟩ := exists_ratio (t := p.tgt - (p.src - X.ω)) good me pζ small
      (show _ ≤ X.τ by linarith [(window (deg p m).2).1.2, (X.second _ (window (deg p m).1).2).1.1]) (letter (Z C chart) p)
    exact ⟨den, num, ⟨a.1, by convert a.2 using 2; ring⟩, fun _ => b⟩
  choose den num sec ratio using ratio
  let C' : Chart c.R j := { C with e, den, num, mem := sec }
  replace good : (Z C' chart).Good c.Y X.𝓣 (ε + ε) := { good with row := { good.row with }, lifts := fun t m => { good.lifts t m with } }
  refine ⟨C', ⟨rfl, (ratio · · |>.imp_right And.left)⟩, fun Λ _ G A free => ?_⟩
  replace le : 8 * m * ((ε + ε) / (j + 1)) ≤ δ / (j + 1) := by grw [← mul_div_assoc, le]
  have thick : A.IsThick G c.Y {0} m A.Γ := ⟨free.thick, le_rfl⟩
  replace mem (s) (m : s ∈ X.few) : od (ev (ev s)) ∈ (sections c.R).sec (X.ω - X.e) := Image.move_mem _ (Image.move_mem _ (Image.move_mem _ (mem s m)))
  have link (t) (mt : t ∈ Set.Icc w τ) := good.link free (mt.2.trans top) (Image.move_mem even <| mem · ·) (by
    have := Extension.len (fun _ : Unit => φ.has_one) (φ.has_row X.eqs good.mem) (Set.empty_subset _) (t := t) (by linarith [mt.2, fits.top]) X.ω
    simp only [iSup_const, Set.range_const, Layer.idealInDegree, Layer.img, Layer.gens, Set.image_empty, iSup_emptyset, sup_bot_eq, Set.union_empty, sub_zero, Rat.cast_zero] at this
    refine this.trans_le ((mul_le_mul_right (upper t mt) _).trans ?_)
    rw [← mul_assoc, scale, ← ENNReal.div_eq_inv_mul]; gcongr; exact le_self_add)
    (coker fits sub scale (fun s : X.few => ((congrArg (φ.Has _ _ · _) (one_mul _)).mp (φ.has_one.right (mem s s.2))).congr (fun _ => rfl) rfl) (t := t) (by linarith [mt.2]) (by linarith)
      (few t mt) |>.trans' (by
        have := (Z C' chart).up_mul (a := t) (b := t) le_rfl (show _ ≤ X.τ + 2 * X.ω by linarith [mt.2])
        rw [AddChar.map_zero_eq_one] at this; simp only [lat, ← mul_assoc, sub_sub_cancel]; exact le_of_eq (by erw [this]; rfl))) le
  have few {N : ℝ≥0∞} (l : N ≤ 23 := by norm_num) : N * (δ / (j + 1)) ≤ 23 * δ / (j + 1) := by grw [l, mul_div_assoc]
  have one := (one_mul _).ge.trans (few (N := 1))
  refine ⟨fun t mt => ?_, fun a near t mt t' mt' v v' σ q σ' q' x y comm low mσ mq => ?_, fun Rel sub st => ?_⟩
  · have h := link t mt
    refine ⟨⟨h.source, fun z => sup_le h.sub (rows_sub good z t),
      (h.into' · |>.trans one), (h.onto' · |>.trans one), h.rels.trans one, h.gens.trans ((one_add_mul ..).ge.trans few), h.ker.trans few,
      fun z => ⟨(h.rows_into z).trans few, (h.rows_onto z).trans few⟩⟩, fun a ma l => ?_⟩
    obtain ⟨pa, swaps⟩ := swaps a ma
    have scalar : IsScalar (c.Θ a) := Layer.scalar_theta _
    have s : Swaps (Z C' chart) c.Y a (c.Θ a) ((ε + ε) / (j + 1)) := ⟨pa, scalar, ⟨theta a ma, c.Θ_mem pa⟩, fun {t T} (p : X.ω ≤ t) (l : _ ≤ X.τ) (m : T ∈ Set.Icc X.ω X.τ) => by
      have one := (φ.has_fst (theta a ma)).right (ϑ.mem pa); have two := (φ.has_fst (fits.powers a pa)).right (c.Θ_mem pa)
      rw [zero_add] at one two
      have := And.intro (pair fits sub scale one two (by linarith) (by linarith [m.2]) (swaps t T p l m true)) (pair fits sub scale two one (by linarith) (by linarith [m.2]) (swaps t T p l m false))
      simp only [lat, add_sub_cancel_right, scalar.ev_eq, (ϑ.scalar _).ev_eq, ← mul_assoc] at this
      rw [mul_assoc _ (ϑ a), ϑ.mul (c := 0), AddChar.map_zero_eq_one, mul_one] at this
      rwa [← (Z C' chart).up_mul (a := t) (b := t + a) pa (show _ ≤ X.τ + 2 * X.ω by linarith)]⟩
    have k := s.images good le h (low.trans mt.1) (l.trans top)
    exact ⟨k.1.trans ((two_mul _).ge.trans few), k.2.trans ((two_mul _).ge.trans few), s.rels good t, fun m z =>
      (s.ker good le h (low.trans mt.1) (l.trans top) (link _ ⟨by linarith [mt.1], l⟩) (window m).2 (gap t m a ma) z).imp (·.trans few) (·.trans few)⟩
  · obtain ⟨_, _⟩ := mt; obtain ⟨_, _⟩ := mt'
    have side {b d σ σ'} (p : 0 ≤ d) (l : b ≤ τ) (m : ev σ ∈ μ.𝓡.sec (b - (t - v))) (m' : σ' ∈ (sections c.R).sec (t' + v' - d)) :
        φ.Has (X.τ + 2 * X.ω - (t - v)) (t' + v') (c.square.snd (ϑ d * ev σ') * c.square.fst (ϑ (X.τ + 2 * X.ω - b) * ev σ)) _ :=
      ((φ.has_fst (μ.𝓡.mul_mem (fits.powers (X.τ + 2 * X.ω - b) (by linarith)) m)).left (Graded.mul_mem _ (ϑ.mem p) (Image.move_mem even m'))).congr fun _ => rfl
    have ratio {v σ q} (b d) (h : IsRatio c η (t' - t) v a σ q) (e : d + (t' - t) = b) : ‖ev a * (ϑ b * ev σ) - ϑ d * ev q‖ ≤ η := by
      refine le_of_eq_of_le (congrArg _ ?_) ((Laurent.rank_mul_le_right (ϑ d) _).trans ((norm_hom ev _).trans_le h.near))
      rw [map_sub, map_mul, map_mul, show origin c _ = ϑ (t' - t) from rfl, (ϑ.scalar _).ev_eq, mul_sub, mul_assoc, ← mul_assoc (ϑ d), ϑ.mul e, (ϑ.comm ..).left_comm]
    have has := (side (d := t') (by linarith) ‹t' ≤ τ› (sub_add t' t v ▸ mq) (σ' := σ') (by simpa using y.den)).sub
      (side (d := t) (by linarith) ‹t ≤ τ› (σ := σ) (by simpa using mσ) (σ' := q') (by rw [add_sub_right_comm]; exact y.num))
    have small := thin fits sub scale (N := 1) (T := X.ω) (by omega) (fun _ => has) (fun _ => (nearly_keeps (R := c.R) c.square.fst c.square.snd
      (fun s => ⟨Pair.fst_mem (P := c.square.toPair) s, Pair.snd_mem (P := c.square.toPair) s⟩) near ((ϑ.comm ..).mul_left (comm.map ev)) (ratio _ _ x (by ring))
        (ratio _ _ y (by ring))).mono le_rfl fine) le_rfl (by linarith)
    have sec := φ.is.mem_sec (has.mem' (X.τ + 2 * X.ω) 0)
    rw [has.2, show Blur.ModuleRanks.second true _ - Blur.ModuleRanks.second true _ = t' + v' by exact sub_sub_cancel 0 _] at sec
    replace small := Atlas.transfer (X := Z C' chart) (δ := (ε + ε) / (j + 1)) (T := fun _ : Fin 1 => X.ω) (y := Empty.elim) (t := 0) thick (by simp)
      (fun _ => ϑ.isAffine (const_mul_mem (μ.π ..).2 sec)) nofun (by rintro g m; rw [Finset.mem_singleton.1 m, sub_zero]; exact (c.Y.G.anti_right le_sup_right).trans small) (t' + v')
    rw [iSup_const, iSup_of_empty, A.im_lat] at small
    refine le_of_eq_of_le (congrArg (fun x => G (A.im x _) ⊥) ?_) (small.trans (le_self_add.trans ((le_of_eq_of_le (show _ + 6 * m * ((ε + ε) / (j + 1)) = _ by ring) le).trans one)))
    have eq {b σ} (σ') (l : b ≤ τ) (m : ev σ ∈ μ.𝓡.sec (b - (t - v))) : ev (ev σ') * C.L b * μ.π (t - v) b (ev σ) = L * ((Z C' chart).up (X.τ + 2 * X.ω) * (ev (ϑ b * ev σ') *
        μ.π (X.τ + 2 * X.ω - (X.τ + 2 * X.ω - b + (b - (t - v)))) (X.τ + 2 * X.ω) (ϑ (X.τ + 2 * X.ω - b) * ev σ)) * ϑ (-(t' + v'))) * ϑ (t' + v' - X.ω) := by
      have p := fits.powers (X.τ + 2 * X.ω - b) (by linarith)
      obtain ⟨u, -, e⟩ := μ.is.one_eq (X.τ + 2 * X.ω)
      rw [show (Z C' chart).up (X.τ + 2 * X.ω) = od u by simpa [Atlas.up, Z] using e, ← (Variety.commute_evenEmbedding_oddEmbedding (ϑ b * ev σ') u).left_comm, ← e,
        sub_add_sub_cancel, sub_sub_cancel,
        (Z C' chart).mul μ.𝓡.one_mem (μ.𝓡.mul_mem p m), one_mul, ← (Z C' chart).mul (b := b) p m, chart (l.trans top), map_mul, (ϑ.scalar _).ev_eq, ← mul_assoc L, mul_assoc _ (ϑ _),
        ϑ.mul (c := -X.ω), ← (ϑ.comm (-X.ω) _).eq, ← ϑ.mul (a := -X.ω) (b := b) (c := b - X.ω)]
      simp only [mul_assoc, ← (ϑ.comm _ (ev _)).left_comm, ← (ϑ.comm _ L).left_comm, (aside_ev lies _).left_comm]; rfl
    simp only [mul_sub, sub_mul]; exact congrArg₂ _ (eq σ' ‹t' ≤ τ› (sub_add t' t v ▸ mq)) (eq q' ‹t ≤ τ› (by simpa using mσ))
  have lift {t} (m : t ∈ 𝓓) := good.liftable (Rel := Rel) thick (window m).2 ((window m).1.2.trans top) (sub t) (fun a b _ m => st t a b ⟨_, m, rfl⟩) le
  refine ⟨fun m => ⟨(lift m).into.trans ((one_mul _).ge.trans few), (lift m).onto.trans ((two_mul _).ge.trans few)⟩, fun {p} mp => ?_⟩
  obtain ⟨a, b⟩ := deg p mp; obtain ⟨rank, comm, eq⟩ := ratio p mp
  refine ((lift b).defect (e := p.src - e) (link _ (window b).1) (lift a) ?_ comm
    (le_trans (moves_letter good thick (has p mp) (window a).2 ((window b).1.2.trans top)) le) eq ?_).trans (add_le_add le_rfl few)
  · rw [← A.im_mul, (Z C' chart).mul (has p mp) μ.𝓡.one_mem, mul_one, ← one_mul (ev _), ← (Z C' chart).mul (b := p.tgt) μ.𝓡.one_mem (has p mp)]; exact (A.holds (μ.π ..).2 _).le _
  have := Atlas.coker_le (x := 1) (t := p.src) (a := fun _ : Unit => p.src - e) (f := fun _ => den p) thick (one_mem _) fun _ => by simpa using (sec p).1
  simp only [Ambient.im, map_one, Module.End.one_eq_id, Submodule.map_id, iSup_const] at this
  exact ENNReal.div_le_div_right (this.trans (slim _ a _ (sec p).1 rank)) _

end FormsAsCovers.Summit.Robustness.Slow
