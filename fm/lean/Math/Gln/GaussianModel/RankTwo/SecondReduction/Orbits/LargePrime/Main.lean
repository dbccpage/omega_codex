import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.BezoutInLimit
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.LatticesInPieces
import Gln.GaussianModel.RankTwo.Points.Line.Bezout
import Gln.GaussianModel.RankTwo.Points.Line.MemberDirections

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology RankTwoForms.Integers.Orbits Finset Line
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Rules W) {α : Type} [Fintype α] {q : RayPrime} {a w η : ℝ}

theorem dist_member_far (m : Member) (v g z) :
    dist (Y.member (far q (v * g, z)) m) (Y.member (far q (g, z)) m) ≤ √(Y.C * (size m.g ^ 2 * move v)) := by
  have n := ((Near.of_move (P := (far q (g, z)).scale (m.leg 0) (m.leg 1)) v).translate m.g).symm
  exact Real.le_sqrt_of_sq_le (Y.dist_near (by convert n using 1 <;> ext : 1 <;> simp [mul_assoc]))

theorem member_far_add [q.Principal] (m : Member) (l : m.scale 1 ≤ m.scale 0 * q) (g z) (j : FldInt) :
    Y.member (far q (g * fricke, -(z + intEmb j))) m = Y.member (far q (g * slide (j * q.inv) * fricke, -z)) m := by
  have e (θ : Adele) : slide θ * fricke = fricke * upper (-θ) := by rw [fricke_mul_upper, neg_neg]
  have n := Near.upper (B := m.g * (g * fricke * dil q.leg⁻¹)) (α := -z) (s := m.leg 0 * q.leg) (w := m.leg 1 * 1) (by simpa only [mul_one, Leg.coe_mul, q.coe_leg] using! l) (-j)
  refine (Y.val_eq ?_).symm
  convert n using 1 <;> ext : 1 <;> simp [far_eq, add_comm]
  rw [mul_assoc g, e]; simp [mul_assoc, dil_mul_upper, mul_comm, q.inv_eq]

def moves (u : α → G) (η : ℝ) : Set G := {v | ∑ a, √(Y.C * (size (u a) ^ 2 * move v)) ≤ η}

theorem moves_mem (u : α → G) (p : 0 < η) : moves Y u η ∈ 𝓝 1 :=
  (Continuous.tendsto' (by fun_prop) (1 : G) 0 (by simp)).eventually_le_const p

variable (p : α → Equiv.Perm Site) (m : α → Member)

theorem dist_product_far {v} (h : v ∈ moves Y (fun a => (m a).g) η) (g z) :
    dist (product Y p m (far q (v * g, z))) (product Y p m (far q (g, z))) ≤ η := by
  refine le_trans ?_ h
  unfold product
  induction (univ : Finset α) using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [sup_cons, sup_cons, sum_cons]; grw [dist_sup_sup, ih, Emb.dist_eq, dist_member_far Y]

theorem exists_isRational (α : Type) [Fintype α] : ∃ n ≥ 0, ∀ {l w s} (p) {m : α → Member} (B), 0 < w → w ≤ s → (∀ a, Fits l w s (m a)) →
    IsRational W w s n fun z => product Y p m (direction B l z) := by
  unfold product
  induction (univ : Finset α) using Finset.cons_induction with
  | empty => exact ⟨0, le_rfl, fun _ _ _ p l _ => .const p l _⟩
  | cons a s _ ih =>
    obtain ⟨n, z, h⟩ := ih
    exact ⟨3 * (4 * Y.C ^ 2 + n) + 2, by positivity, fun p _ B o l f => by simpa only [sup_cons] using ((isRational_member Y (f a) B).perm (p a)).sup (h p B o l f)⟩

variable [Sheaves L] [Places L] (F : Far W) [F.Principal]

theorem eventually_slide (g : G) (e : 0 < η) : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ i in F.𝒰, ∀ (θ : Adele) (j : FldInt) z, ‖j * (F.p i).inv - θ‖ ≤ δ →
    dist (product Y p m (far (F.p i) (g * fricke, -(z + intEmb j)))) (product Y p m (far (F.p i) (g * slide θ * fricke, -z))) ≤ η := by
  have t : Tendsto (fun t : Adele => g * slide t * g⁻¹) (𝓝 0) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [nhdsWithin_le_nhds (eventually_closedBall_subset (t (moves_mem Y (fun a => (m a).g) e)))] with δ h
  filter_upwards [eventually_all.2 fun a => (F.tendsto_q.const_mul_atTop ((m a).pos 0)).eventually_ge_atTop ((m a).scale 1)] with i l θ j z k
  convert dist_product_far Y p m (h (mem_closedBall_zero_iff.2 k)) (g * slide θ * fricke) (-z) using 2
  refine sup_congr rfl fun a _ => congrArg _ ((member_far_add Y _ (l a) ..).trans ?_)
  simp only [← mul_assoc, inv_mul_cancel_right]; rw [mul_assoc g _ (slide θ), ← slide_add, sub_add_cancel]

variable [Countable F.I] {p}

theorem lim_product (d : Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) (P : F.I → Problem) :
    (F.limit.lim fun i => product Y p m (P i)) = univ.sup fun a => perm (p a) (F.member Y P (m a)) := by
  unfold product
  induction (univ : Finset α) using Finset.cons_induction with
  | empty => simp
  | cons a s n ih =>
    have u {L : Lin} (X : L.Sub Unit) : X.pow Unit = X := by ext; simp
    simpa only [sup_cons, u, ih, ValuedLimit.lim_perm] using! F.limit.lim_sup_pow (X := fun i => perm (p a) (Y.member (P i) (m a)))
      (Q := fun i => s.sup fun a => perm (p a) (Y.member (P i) (m a))) disjoint_compl_right (.of_forall fun _ => On.image (Y.on _) (p a))
      (.of_forall fun _ => Class.finsetSup _ fun b k => On.compl (On.image (Y.on _) (p b)) (d (ne_of_mem_of_not_mem k n).symm))

omit [Countable F.I] in
variable (α) in
theorem exists_bounds : ∃ C > 0, ∃ h : ℝ → ℝ → ℝ, ∀ (u : α → G) {a w : ℝ}, 0 < a → 0 < w →
    ∃ B : Bounds, (B.b = C * a ∧ B.order = fun M η => w * h (M / a) (η / a)) ∧ B.moves = moves Y u ∧
    ∀ {F : Far W} [F.Principal] [Countable F.I] (P : F.Polys) {p : α → Equiv.Perm Site} {m : α → Member}, (Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) →
      (∀ x, Disjoint P.low.sites (p x '' Y.sites)) → (∀ x, (m x).g = u x ∧ (m x).scale 0 ≤ a ∧ w ≤ (m x).scale 1) →
        P.System (fun z => univ.sup fun x => perm (p x) (F.value Y z (m x))) B := by
  obtain ⟨n, z, rat⟩ := exists_isRational Y α
  choose! Λ hΛ bez using fun M η (e : 0 < η) => ((eventually_ge_atTop 0).and (eventually_bezout W (M + 1) (half_pos e))).exists
  choose! h pos bez using fun M η e => bez M η e n
  refine ⟨n + 1, by positivity, h, fun u a w ha hw => ?_⟩
  replace pos M η (e : 0 < η) := mul_pos hw (pos (M / a) _ (div_pos e ha))
  refine ⟨⟨(n + 1) * a, _, moves Y u, by positivity, @pos, moves_mem Y u⟩, ⟨rfl, rfl⟩, rfl, fun {F} _ _ P p m d off fit => ?_⟩
  obtain rfl : (fun x => (m x).g) = u := funext fun x => (fit x).1
  simp only [value, ← F.lim_product Y m d]
  have o (Q) : On (⋃ x, p x '' Y.sites) (product Y p m Q) := Class.finsetSup _ fun x _ => On.mono (On.image (Y.on _) (p x)) (Set.subset_iUnion (p · '' Y.sites) x)
  replace off := Set.disjoint_iUnion_right.2 off
  have r (Q : F.I → Problem) : rk (F.limit.lim fun i => product Y p m (Q i)) = 1 - 1 / 2 ^ Fintype.card α :=
    F.limit.rk_lim_eq (tendsto_const_nhds.congr fun i => by linarith [corank_product Y (m := m) d (Q i)])
  have σ (g) : rank (fun z => F.limit.lim fun i => product Y p m (far (F.p i) (z i))) g = 1 / 2 ^ Fintype.card α := by
    simp only [rank, r, tendsto_const_nhds.limUnder_eq, sub_sub_cancel]
  refine ⟨⟨_, Set.countable_iUnion fun _ => Y.countable.image _, off, fun _ => F.limit.on_lim (.of_forall fun _ => o _)⟩, by simp [r, σ], fun _ _ _ _ _ => by simpa only [r, σ] using tendsto_const_nhds,
    fun g z _ k => F.limit.dist_lim_le (.of_forall fun i => by simpa only [dir, mul_assoc] using! dist_product_far Y p m k (g * fricke) (-z i)),
    fun g z j θ t => eq_of_forall_dist_le fun η e => ?_, fun g M η v e k => ?_⟩
  · obtain ⟨δ, h, l⟩ := ((F.eventually_slide Y p m g e).and self_mem_nhdsWithin).exists
    exact F.limit.dist_lim_le ((h.and (t (Metric.closedBall_mem_nhds θ l))).mono fun i h => h.1 θ (j i) (z i) (mem_closedBall_iff_norm.1 h.2))
  rw [σ]
  refine P.rankLe_of_primes (A := fun i z => product Y p m (far (F.p i) z)) (fun _ _ => On.compl (o _) off) k.1 (pos M η e) (by linarith [k.1, k.2])
    (lt_add_of_pos_right M ha) (add_lt_add_right (half_lt_self e) _) (fun _ => F.eventually_slide Y p m g) fun κ _ => ?_
  filter_upwards [eventually_all.2 fun a => (F.tendsto_q.const_mul_atTop ((m a).pos 0)).eventually_ge_atTop ((m a).scale 1),
    (F.tendsto_q.const_mul_atTop ha).eventually_ge_atTop w] with i l l' S ε jets mass
  have q := F.q_pos i
  have s : ((Width.N τ).times (F.q i)).scale = (F.q i : ℕ) := by simp
  replace rat := rat (l := ((F.p i).leg, 1)) p (m := m) (g * fricke * dil (F.p i).leg⁻¹) hw l' fun x =>
    ⟨hw, by simpa using (fit x).2.2, by simpa only [Leg.coe_one, mul_one, RayPrime.coe_leg] using! l x, by simpa only [RayPrime.coe_leg] using! mul_le_mul_of_nonneg_right (fit x).2.1 q.le⟩
  have b := bez (M / a) _ (div_pos e ha) (d := n + 1) (v := v) (P.frames i) κ (S := S) (c := id) (ε := ε) (N := ⊤) rat
  simp only [s, mul_div_cancel_right₀ _ q.ne', add_one_mul (M / a), div_mul_cancel₀ _ ha.ne', mul_comm _ w] at b
  simp only [far_eq]
  refine (b q (Class.top _) (fun _ => P.sites_frames i ▸ On.compl (o _) off) (fun _ => le_top) jets mass k.1 (by linarith [k.2]) (Eventually.frequently ?_)).trans_eq ?_
  · have := hΛ (M / a) _ (div_pos e ha)
    obtain ⟨γ, γ0, lγ⟩ := exists_pos_mul_lt (mul_pos ha q) (1 + Λ (M / a) (η / a) * (a * (F.q i : ℕ)))
    refine (rat.degree γ0).mono fun ζ ⟨X, x, y, w⟩ => ?_
    have := Real.log_natCast_nonneg ζ
    grw [tiltHt_le (by positivity) x, y, w]; nlinarith
  · rw [limitRk, (tendsto_const_nhds.congr (f₁ := fun _ => 1 - 1 / 2 ^ Fintype.card α) fun _ => by rw [← corank_product Y d, sub_sub_cancel]).limUnder_eq]
    simp; field

variable {F} (P : F.Polys)

theorem Polys.exists_system (d : Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) (o : ∀ x, Disjoint P.low.sites (p x '' Y.sites)) :
    ∃ B, P.System (fun z => univ.sup fun x => perm (p x) (F.value Y z (m x))) B := by
  obtain ⟨_, -, _, h⟩ := exists_bounds Y α
  obtain ⟨a, ha, x⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun x => eventually_ge_atTop ((m x).scale 0))).exists
  obtain ⟨w, y, hw⟩ := ((eventually_all.2 fun x => Ioc_mem_nhdsGT ((m x).pos 1)).and self_mem_nhdsWithin).exists
  exact (h (fun x => (m x).g) ha hw).imp fun _ h => h.2.2 P d o fun k => ⟨rfl, x k, (y k).2⟩

omit [Countable F.I] in
theorem exists_bounds_member : ∃ C > 0, ∃ h : ℝ → ℝ → ℝ, ∀ (u : G) {a w : ℝ}, 0 < a → 0 < w →
    ∃ B : Bounds, (B.b = C * a ∧ B.order = fun M η => w * h (M / a) (η / a)) ∧ B.moves = moves Y (fun _ : Unit => u) ∧
    ∀ {F : Far W} [F.Principal] [Countable F.I] (P : F.Polys) {m : Member}, Disjoint P.low.sites Y.sites → m.g = u → m.scale 0 ≤ a → w ≤ m.scale 1 → P.System (F.value Y · m) B := by
  obtain ⟨C, c, f, h⟩ := exists_bounds Y Unit
  refine ⟨C, c, f, fun u a w x y => (h (fun _ => u) x y).imp fun B h => ⟨h.1, h.2.1, fun P m d e k l => ?_⟩⟩
  simpa [perm_one] using h.2.2 P (p := 1) (m := fun _ => m) Subsingleton.pairwise (by simpa) fun _ => ⟨e, k, l⟩

end RankTwoForms.Points.Far
