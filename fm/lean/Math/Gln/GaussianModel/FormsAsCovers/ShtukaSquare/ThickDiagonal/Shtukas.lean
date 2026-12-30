import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Monomials
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.TorsionFree
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SquareProperties
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Main

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand hiding twist_eq twist_twist
open GaussianFoundations GaussianFoundations.Laurent Filter Topology MeasureTheory Square
open QuaternionForms hiding red ulim len
open Grand.Variety (late ev od emb)
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground)
open scoped FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n}

theorem Square.generate_of_le {S : Square L n} {V : Type} [AddCommGroup V] [Module ℚ V] {x : AddChar V S.R₁} {K : Set V} (y : Bool)
    (mem : ∀ {t : ℚ} {u}, 0 ≤ t → u ∈ K → x (t • u) ∈ S.sec₁ t) (big : ∀ r > (0 : ℚ), ∀ s > (0 : ℚ), ∀ e > (0 : ℚ), .ofReal (S.vol * (r * s) ^ S.d) ≤
      S.G (⨆ u : K × K, S.im (S.side y (x (r • u.1.1)) * S.side (!y) (x (s • u.2.1))) (e, e)) ⊥) {t : ℚ} {a b : ℝ} (pt : 0 < t) (pa : 0 < a) (pb : 0 < b) :
    S.G (S.Γ (bidegree y (a + t) b)) (⨆ u ∈ K, S.im (S.side y (x (t • u))) (bidegree y a b)) = 0 := by
  have sub : ⨆ u ∈ K, S.im (S.side y (x (t • u))) (bidegree y a b) ≤ S.Γ (bidegree y (a + t) b) :=
    iSup₂_le fun u m => by simpa [add_comm a] using im_le (side_mem (mem pt.le m) y) (bidegree y a b)
  have p : 0 < a + t := by positivity
  rw [← nonpos_iff_eq_zero, ← ENNReal.add_le_add_iff_right (ne_top (Y := ⊥) sub), S.G.add_of_le sub bot_le, zero_add,
    show S.G (S.Γ _) ⊥ = .ofReal (S.vol * ((a + t) * b) ^ S.d) by cases y; exacts [mul_comm _ b ▸ S.len_eq pb p, S.len_eq p pb]]
  refine le_of_forall_lt fun c l => ?_
  obtain ⟨δ, q, l₁, l₂, l⟩ : ∃ δ > 0, δ < a ∧ δ < b ∧ c < .ofReal (S.vol * ((a + t - δ) * (b - δ)) ^ S.d) :=
    ((eventually_lt_nhds pa).and ((eventually_lt_nhds pb).and ((ENNReal.tendsto_ofReal (Continuous.tendsto (by fun_prop) 0)).eventually_const_lt (by simpa)))).exists_gt
  obtain ⟨r, r₁, r₂⟩ := exists_rat_btwn (sub_lt_self (a + t) q); obtain ⟨s, s₁, s₂⟩ := exists_rat_btwn (sub_lt_self b q)
  obtain ⟨e, pe, le⟩ := exists_pos_rat_lt (lt_min (sub_pos.2 r₂) (sub_pos.2 s₂))
  have tr : t < r := Rat.cast_lt (K := ℝ) |>.1 (by linarith)
  have ps : 0 < s := Rat.cast_pos (K := ℝ) |>.1 (by linarith)
  have pv := S.vol_pos; have pr := pt.trans tr; have := sub_pos.2 l₂; have : 0 < a + t - δ := by linarith [Rat.cast_pos (K := ℝ) |>.2 pt]
  refine l.trans_le (le_trans (by gcongr) ((big r pr s ps e pe).trans ((S.G.anti_right le_rfl).trans ?_)))
  rw [← len_theta (bidegree y (a + t - r - e) (b - s - e)), Submodule.map_bot, Submodule.map_iSup]
  refine S.G.mono_left (iSup_le fun u => le_iSup₂_of_le u.1.1 u.1.2 ?_)
  rw [← im_mul, show r • u.1.1 = t • u.1.1 + (r - t) • u.1.1 by module, x.map_add_eq_mul, map_mul, mul_assoc, (theta_comm ..).left_comm, im_mul,
    show ((e : ℝ), (e : ℝ)) = bidegree y e e by cases y <;> rfl]
  refine Submodule.map_mono ((im_le (S.mul_mem (IsDenom.theta (bidegree_nonneg (sub_pos.2 (lt_min_iff.1 le).1).le (sub_pos.2 (lt_min_iff.1 le).2).le)).mem
    (S.mul_mem (side_mem (mem (sub_pos.2 tr).le u.1.2) y) (side_mem (mem ps.le u.2.2) !y))) _).trans_eq (congrArg _ ?_))
  rw [show bidegree (!y) s 0 = bidegree y 0 s by cases y <;> rfl]; simp only [bidegree_add, Rat.cast_sub]; congr 1 <;> ring

theorem Square.mul_mem₁ {S : Square L n} {s s' : S.R₁} {t t' : ℝ} (h : s ∈ S.sec₁ t) (k : s' ∈ S.sec₁ t') : s * s' ∈ S.sec₁ (t + t') :=
  ⟨by simpa using S.mul_mem h.1 k.1, by simpa using S.mul_mem h.2 k.2⟩

variable {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))}
  {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} [NeZero (2 * frank n - 2)] (Q : HodgeSquare M) {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n)
  {a : Chain n → ℝ}

variable (M) in
def mono : AddChar V M.X.Lim := (UltraPower.diag (F := M.X.F) late).toRingHom.toMonoidHom.compAddChar M.x

variable (V a) in
def HasRows : Prop := ∀ w > 0, ∃ Z : Finset V, (∀ z ∈ Z, z.1 ∈ thetas n) ∧ ∀ c : Chain n, Hodge.IsGeneric c → ∃ z ∈ Z, Hodge.divisor c z ≤ w * a c

omit [NeZero (2 * frank n - 2)] in
theorem exists_rows (two : 2 ≤ frank n) {e : ℕ} (z : e ≠ 0) (big : ∀ c, Hodge.IsGeneric c → Hodge.height e c ≤ 2 * a c) :
    ∃ T : Set (Grand.Test (Fin n) ℝ), T.Countable ∧ ∀ V : Submodule ℚ (Grand.Test (Fin n) ℝ), T ⊆ V → HasRows V a := by
  classical
  choose Φ all small using fun k : ℕ => Hodge.exists_row n two z (Nat.one_div_pos_of_nat (n := k)) one_pos one_pos
  refine ⟨⋃ k, Φ k, Set.countable_iUnion fun _ => Finset.countable_toSet _, fun V sub w p => ?_⟩
  obtain ⟨k, l⟩ := exists_nat_one_div_lt (half_pos p)
  refine ⟨(Φ k).subtype _, fun z m => all k _ (Finset.mem_subtype.1 m), fun c g => ?_⟩
  obtain ⟨φ, m, le⟩ := small k c g
  exact ⟨⟨φ, sub (Set.mem_iUnion_of_mem k m)⟩, Finset.mem_subtype.2 m, le.trans ((mul_le_mul l.le (big c g) (Hodge.height_nonneg ..) (half_pos p).le).trans_eq (by ring))⟩

variable (γ) in
def NearlyContainsFixedTheta : Prop := ∀ η > (0 : ℚ), ∃ u : V, u.1 ∈ thetas n ∧ ∀ᶠ i in late, ∃ v : V, v.1 ∈ thetas n ∧ η • v = γ i + (η - 1) • u

variable (a) in
def HasOrders : Prop := ∀ y (P : Skoda.Places (Q.square mem) 𝓖), ∃ c : P.Index → Chain n, ∀ u : V, u.1 ∈ thetas n → ∀ t > (0 : ℚ), ∀ᵐ ω ∂P.μ, Hodge.IsGeneric (c ω) ∧
  letI s := t * (Hodge.divisor (c ω) u - a (c ω))
  QuaternionForms.Within s s (P.val ω ((Q.square mem).side y (HodgeSquare.theta M γ (-t) * mono M (t • u))))

instance : Variety.Consts (Op (ground 𝓖).k.lin) (Q.square mem).F := Q.consts
instance : Variety.Serves (Op (ground 𝓖).k.lin) (Q.square mem).F := Q.serves
instance : NeZero (Q.square mem).d := ‹NeZero (2 * frank n - 2)›

set_option maxHeartbeats 800000

theorem models : (Q.square mem).Models (K := Op (ground 𝓖).k.lin) Q.tower := ⟨fun m => ⟨m.1, Q.poly_of_sample m.2⟩, rfl, fun _ _ _ _ => rfl⟩

theorem root_side {k : ℕ} (ne : k ≠ 0) (y) (u : ℕ → V) : UltraPower.map late ((Q.square mem).root k) ((Q.square mem).side y (UltraPower.mk (F := M.X.F) late (M.x <| u ·))) =
    (Q.square mem).side y (UltraPower.mk (F := M.X.F) late fun i => M.x ((k : ℚ)⁻¹ • u i)) := by
  rw [show (Q.square mem).root k = Q.flow ⟨k, by positivity⟩ from dite_eq_right ne]
  cases y
  · change UltraPower.map late (Q.flow _) (UltraPower.map late Q.x _) = UltraPower.map late Q.x _; simp only [UltraPower.map_mk, Q.flow_x, M.root_x]
  · change UltraPower.map late (Q.flow _) (UltraPower.map late Q.y _) = UltraPower.map late Q.y _; simp only [UltraPower.map_mk, Q.flow_y, M.root_x]

theorem hasRoots : (Q.square mem).HasRoots := fun {k} ne D => by
  have this (y t) : UltraPower.map late ((Q.square mem).root k) ((Q.square mem).side y ((Q.square mem).Θ t)) = (Q.square mem).side y ((Q.square mem).Θ ((k : ℝ)⁻¹ * t)) :=
    (root_side Q mem ne y _).trans <| congrArg _ <| congrArg (UltraPower.mk (F := M.X.F) late) <| funext fun i => congrArg M.x <| by
      rw [show (fun _ : Unit => (k : ℝ)⁻¹ * t) = (k : ℚ)⁻¹ • fun _ => t by ext; simp [Rat.smul_def], FormsAsCovers.Blur.True.approx_smul, smul_smul]; rfl
  exact (map_mul ..).trans (congrArg₂ _ (this true D.1) (this false D.2))

theorem mono_mem {t : ℚ} {u : V} (p : 0 ≤ t) (m : u.1 ∈ thetas n) : mono M (t • u) ∈ (Q.square mem).sec₁ t :=
  Q.mem_sec₁ mem <| M.X.tower.scalar_mem (a := FormsAsCovers.Blur.True.real fun _ => t) <| .of_forall fun _ => by
    rw [FormsAsCovers.Blur.True.approx_rat]; exact (M.scalars p).ge ⟨_, ⟨u, m, rfl⟩, rfl⟩

omit [NeZero (2 * frank n - 2)] in
theorem isScalar_mono (u) : FormsAsCovers.Blur.True.IsScalar (mono M u) := FormsAsCovers.Blur.True.isScalar_mk (.of_forall fun _ => M.scalar u)

theorem isTame (settles : NearlyContainsFixedTheta γ) {u : V} (m : u.1 ∈ thetas n) : (Q.square mem).IsTame (mono M u) := fun w pw ε p => by
  obtain ⟨η, q, l⟩ := exists_pos_rat_lt (half_pos pw)
  obtain ⟨v, mv, rest⟩ := settles η q
  have tail : HodgeSquare.theta M γ 1 * mono M ((η - 1) • v) ∈ (Q.square mem).sec₁ η := Q.mem_sec₁ mem <| Set.mem_of_eq_of_mem (map_mul (UltraPower.mk late) ..).symm <|
    M.X.tower.scalar_mem (a := FormsAsCovers.Blur.True.real fun _ => η) <| rest.mono fun i ⟨r, k, e⟩ => by
      rw [FormsAsCovers.Blur.True.approx_rat, M.scalars q.le, show (fun _ : Unit => (1 : ℝ)) = FormsAsCovers.Blur.True.real 1 from funext fun _ => Rat.cast_one.symm]
      exact ⟨_, ⟨r, k, e⟩, by simp [M.x.map_add_eq_mul]; rfl⟩
  have Θ {t} (p : 0 ≤ t) : HodgeSquare.theta M γ t ∈ (Q.square mem).sec₁ t := (Q.square mem).Θ_mem p
  have sΘ (t) : FormsAsCovers.Blur.True.IsScalar (HodgeSquare.theta M γ t) := FormsAsCovers.Blur.True.isScalar_mk (.of_forall fun _ => M.scalar _)
  obtain ⟨f, σ, τ, uf, mσ, mτ, uσ, near⟩ : ∃ (f : Op (Sht (matrices L) n)) (σ τ : M.X.Lim), IsUnit f ∧ σ ∈ (Q.square mem).sec₁ η ∧ τ ∈ (Q.square mem).sec₁ η ∧ IsUnit σ ∧
      ‖mono M (v - u) * ev (UltraPower.diag late (emb _ M.X.F f)) * od σ - τ‖ ≤ ε / 2 := by
    obtain rfl | ne := eq_or_ne u v
    · exact ⟨1, _, _, isUnit_one, Θ (by positivity), Θ (by positivity), (sΘ η).1, by simpa [(sΘ η).odd_eq_self] using (half_pos p).le⟩
    let ψ : Exponent n := ⟨u.1 - v.1, by simp [m.2.1, mv.2.1], by simp [integral_sub u.1.integrable v.1.integrable, m.2.2, mv.2.2]⟩
    obtain ⟨i, σ, x, τ, y, unit, near⟩ := (M.tame (ψ := ψ) (u - v).2 (fun e => ne (Subtype.ext (sub_eq_zero.1 (congrArg Exponent.val e)))) q (half_pos p)).exists
    rw [map_mul, map_mul, show UltraPower.diag late (M.x (-⟨ψ.val, _⟩)) = mono M (v - u) from congrArg (mono M) (neg_sub u v), (isScalar_mono _).ev_eq] at near
    exact ⟨_, σ, τ, (𝓖.u ψ i).rep.isUnit.map Volume.ofMap, Q.mem_sec₁ mem x, Q.mem_sec₁ mem y, unit, near⟩
  obtain ⟨c, small, uτ⟩ := Variety.exists_isUnit_add (UltraPower (Op (ground 𝓖).k.lin) late) (HodgeSquare.theta M γ (-η) * τ)
  have rank := (norm_sub_norm_le ..).trans near
  rw [isUnit_iff_rank.1 (((isScalar_mono _).1.mul (((uf.map (emb _ M.X.F)).map (UltraPower.diag late)).map ev)).mul (uσ.map od))] at rank
  rw [rank_unit_mul (sΘ _).1] at small
  replace uτ := (sΘ η).1.mul uτ
  rw [mul_add, ← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul] at uτ
  have mc := mul_mem₁ (Θ (t := η) (by positivity)) (Q.mem_sec₁ mem (t := 0) (M.X.tower.const_mem c))
  rw [add_zero] at mc
  have wide {s s' : M.X.Lim} (x : s ∈ (Q.square mem).sec₁ η) (y : s' ∈ (Q.square mem).sec₁ η) : HodgeSquare.theta M γ (w - (η + η)) * (s * s') ∈ (Q.square mem).sec₁ w := by
    simpa only [sub_add_cancel] using! mul_mem₁ (Θ (t := w - (η + η)) (by linarith)) (mul_mem₁ x y)
  refine ⟨f, _, wide (mono_mem Q mem q.le mv) mσ, _, wide (s' := τ + HodgeSquare.theta M γ η * emb _ M.X.Lim c) tail
    ⟨Set.mem_of_eq_of_mem (map_add ..) (add_mem mτ.1 mc.1), Set.mem_of_eq_of_mem (map_add ..) (add_mem mτ.2 mc.2)⟩, (sΘ _).1.mul ((isScalar_mono _).1.mul uσ),
    (sΘ _).1.mul (((sΘ _).1.mul (isScalar_mono _).1).mul uτ), ?_⟩
  change ‖HodgeSquare.theta M γ 1 * ev (UltraPower.diag late (Q.pair.fixed f)) * od (_ : M.X.Lim) - mono M u * _‖ ≤ ε
  refine le_trans (le_of_eq (congrArg norm ?_)) ((rank_mul_le_right (HodgeSquare.theta M γ (w - (η + η)) * (HodgeSquare.theta M γ 1 * mono M (u + (η - 1) • v))) _).trans
    ((norm_sub_le ..).trans ((add_le_add near ((rank_mul_le_right (HodgeSquare.theta M γ η) (emb _ M.X.Lim c)).trans
      ((OpHom.rank_map ..).trans_le (small.trans rank)))).trans (add_halves ε).le)))
  rw [Q.fixed_eq, map_mul, map_mul, (sΘ _).odd_eq_self, (isScalar_mono _).odd_eq_self, sub_sub _ τ, mul_sub, show η • v = u + (η - 1) • v + (v - u) by module]
  congr 1
  · rw [(mono M).map_add_eq_mul _ (v - u)]
    simp only [mul_assoc, ((sΘ _).commute (ev _)).symm.left_comm, ((isScalar_mono (M := M) _).commute (ev _)).symm.left_comm]
    exact ((sΘ _).commute _).left_comm _
  · simp only [(mono M).map_add_eq_mul, mul_assoc, ((sΘ _).commute (mono M u)).symm.left_comm]

theorem le_len_monos {r s e : ℚ} (pr : 0 < r) (ps : 0 < s) (pe : 0 < e) : .ofReal ((Q.square mem).vol * (r * s) ^ (Q.square mem).d) ≤
    (Q.square mem).G (⨆ u : {v : V | v.1 ∈ thetas n} × {v : V | v.1 ∈ thetas n},
      (Q.square mem).im ((Q.square mem).fst (mono M (r • u.1.1)) * (Q.square mem).snd (mono M (s • u.2.1))) (e, e)) ⊥ := by
  have pv := Q.tower.v_pos
  obtain ⟨C, sub, fin, big⟩ := Q.tower.generate (a := ![r, s]) (t := fun _ => e) (u := Q.tower.v * (r * s) ^ (2 * frank n - 2)) (Fin.forall_fin_two.2 ⟨pr, ps⟩) (fun _ => pe)
    (by positivity) (by simp only [FormsAsCovers.Blur.True.monomial, Fin.prod_univ_two, ← mul_pow]; gcongr <;> simp [pe, NeZero.ne])
  have := fin.fintype
  have low := le_Rk_image Q.tower (s := fun (c : C) _ => c) (t := fun _ => FormsAsCovers.Blur.True.real fun _ => e) (c := 1) (v := Q.tower.v * (r * s) ^ (2 * frank n - 2)) (by positivity)
    fun ε p => .of_forall fun _ => (big _ (sub_lt_self 1 p)).mono fun i l => by
      rw [← Variety.excess_image_oddEmbedding (fin.mul (Q.tower.finite ..)) Set.finite_empty, Set.image_empty] at l
      refine l.trans (Variety.excess_mono le_rfl ?_ le_rfl)
      rintro _ ⟨_, ⟨c, x, z, y, rfl⟩, rfl⟩
      have k := Q.tower.scalar (sub x)
      exact Set.mem_iUnion_of_mem ⟨c, x⟩ ⟨_, ⟨c, rfl, rfl⟩, _, ⟨z, by simpa using y, rfl⟩, by simp only [map_mul, k.ev_eq, k.odd_eq_self]⟩
  rw [one_mul, show FormsAsCovers.Blur.True.real (fun _ => e) = HodgeSquare.deg (e, e) by ext j; fin_cases j <;> rfl] at low
  refine low.trans (Rk.mono_left (iSup_le fun c => ?_))
  obtain ⟨_, x, _, y, eq⟩ := sub c.2
  obtain ⟨_, ⟨u, mu, rfl⟩, rfl⟩ := (M.scalars pr.le).le x; obtain ⟨_, ⟨v, mv, rfl⟩, rfl⟩ := (M.scalars ps.le).le y
  refine le_iSup_of_le (⟨u, mu⟩, ⟨v, mv⟩) (le_of_eq (congrArg (Q.tower.im · _) ?_))
  refine (congrArg (fun c : Q.F => UltraPower.mk late fun _ => c) eq.symm).trans ?_
  exact (map_mul (UltraPower.mk late) (fun _ => _) fun _ => _).trans (congrArg₂ _ (UltraPower.map_mk ..).symm (UltraPower.map_mk ..).symm)

theorem hasThetas (settles : NearlyContainsFixedTheta γ) (rows : HasRows V a) (orders : HasOrders Q mem a) : (Q.square mem).HasThetas 𝓖 (mono M) {v | v.1 ∈ thetas n} where
  convex := FormsAsCovers.Blur.True.convex_thetas.linear_preimage V.subtype
  scalar g u := (isScalar_mono u).2 g
  mem := mono_mem Q mem
  root y u ne := root_side Q mem ne y fun _ => u
  tame := isTame Q mem settles
  generate y := generate_of_le (S := Q.square mem) y (mono_mem Q mem) fun r pr s ps e pe => by
    cases y
    · rw [mul_comm (r : ℝ)]
      exact (le_len_monos Q mem ps pr pe).trans (Gauge.mono_left _ (iSup_le fun u => le_iSup_of_le u.swap
        (le_of_eq (congrArg ((Q.square mem).im · _) (((isScalar_mono _).map (Q.square mem).fst).commute _).eq))))
    · exact le_len_monos Q mem pr ps pe
  row {c} l := by
    classical
    have l' : (1 : ℝ) < c := by exact_mod_cast l
    obtain ⟨Z, sub, small⟩ := rows ((c - 1) / c) (div_pos (by linarith) (by linarith))
    have all := (Finset.forall_mem_insert (γ 0) Z _).2 ⟨mem 0, sub⟩
    refine ⟨insert (γ 0) Z, by simp, all, fun y P u m t p => ?_⟩
    obtain ⟨chain, order⟩ := orders y P
    filter_upwards [order u m t p, Z.eventually_all.2 fun z k => order z (sub z k) (c * t) (by positivity)] with ω ⟨generic, x⟩ y
    obtain ⟨z, k, le⟩ := small _ generic
    refine ⟨z, Finset.mem_insert_of_mem k, (y z k).2.v_le.trans (EReal.coe_le_coe_iff.2 (le_trans ?_ x.mean_mem.1))⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at le
    rw [Rat.cast_mul, mul_comm (c : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [m.1.divisor_nonneg (chain ω)]) (by positivity)

end FormsAsCovers.Blur.Diagonal
