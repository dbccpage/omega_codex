import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.AmbientEmbedding
import Gln.GaussianModel.AllRanks.Variety.Product

noncomputable section
namespace FormsAsCovers.Near.Lift
open GaussianFoundations.Laurent QuaternionForms Set Grand
open Grand.Lift (HasPivots IsSum Fixed Seen Parts exists_spare exists_pack commute_spare)
open GaussianFoundations.TestsBoundedBy (even odd)
variable {K A E : Type} [OpField K] [Ring A] [AddCommGroup E] [Module ℚ E] {d : ℕ} {S : Set Site}

theorem exists_rows {ι : Type} {ρ : ι → A →+* K} (h : HasPivots ρ) (c : S.Countable) (l : S ⊆ range odd) (sites : ∀ i a, Lies (S ∪ (range odd)ᶜ) (ρ i a))
    {N : ℕ → Submodule Kᵐᵒᵖ (ι → K)} (fg : ∀ j, (N j).FG) (fix : ∀ j, Fixed S (N j)) (stable : ∀ j {x : K}, Lies Sᶜ x → ∀ ξ ∈ N j, x • ξ ∈ N j)
    (seen : ∀ j, ∃ F, Seen (N j) F) {J : ℕ} {w : ℕ → ℝ} {n : ℕ → ℕ} (one : ∑ j ∈ .range J, w j = 1)
    (hw : ∀ j < J, 0 < w j ∧ w j ≤ (Rk (N j) ⊥).toReal ∧ (Rk (N j) ⊥).toReal ≤ n j * w j) :
    ∃ (T : Set Site) (σ : A →+* K) (F : Finset ι) (π : ℕ → ι → K), T.Countable ∧ S ⊆ T ∧ T ⊆ range odd ∧ IsSum T ρ σ ∧ (∀ k i, Lies T (π k i)) ∧
      (∀ k a i, π k i * ρ i a = σ a * π k i) ∧ ∀ j < J, Parts (N j) F π (j.pair (n j)) := by
  classical
  choose F seen using seen
  choose e good sum inj _ using fun j => h.exists c l (fg j) (fix j) (seen j)
  obtain ⟨s, mem, split⟩ : ∃ s : Finset (ℕ × ι), (∀ p, p ∈ s ↔ p.1 < J ∧ p.2 ∈ F p.1) ∧ ∀ f : ℕ × ι → ℝ, ∑ p ∈ s, f p = ∑ j ∈ .range J, ∑ i ∈ F j, f (j, i) :=
    ⟨(Finset.range J).biUnion fun j => {j} ×ˢ F j, by grind, fun f => Finset.sum_finset_product _ _ _ (by grind)⟩
  obtain ⟨T, sub, cT, oe⟩ := (lies_pi (x := fun p : s => e p.1.1 p.1.2).2 fun _ => (good ..).2.1).exists_countable
  obtain ⟨m, o⟩ := exists_spare K (c.union cT)
  have off (x) : Lies Sᶜ (m x) := (o x).mono (by grind)
  have me (x p) (k : p ∈ s) : m x ⫫ e p.1 p.2 := (o x).apart (oe.apply ⟨p, k⟩) (by grind)
  have pos {j} (l : j < J) := (hw j l).1.trans_le (hw j l).2.1
  choose! v vv size using fun j (l : j < J) => exists_idempotent K (div_pos (hw j l).1 (pos l)).le (div_le_one_of_le₀ (hw j l).2.1 (pos l).le)
  choose! x y cover using fun j (l : j < J) => Grand.Lift.exists_cover (m := n j) (mul_one 1) (vv j l)
    (by rw [size j l, ← mul_div_assoc, le_div_iff₀ (pos l)]; simpa using (hw j l).2.2)
  obtain ⟨g, hg⟩ : ∃ g : ℕ × ι → K, ∀ p, g p = if p ∈ s then m (v p.1) * e p.1 p.2 else 0 := ⟨_, fun _ => rfl⟩
  have total : ∑ p ∈ s, ‖m (v p.1) * e p.1 p.2‖ = 1 := by
    rw [Finset.sum_congr rfl fun p k => (me _ p k).rank_mul, split, ← one]
    refine Finset.sum_congr rfl fun j k => ?_
    rw [Finset.mem_range] at k
    simp [← Finset.mul_sum, sum, size j k, (pos k).ne']
  obtain ⟨a, b, on, ab, ba⟩ := exists_pack s (fun p k => IsIdempotentElem.mul_of_commute (me _ p k).commute (.map (vv _ ((mem p).1 k).1) m) (good ..).1)
    (fun _ => lies_mul ((o _).mono sdiff_subset) (good ..).2.1) total
  simp only [ite_and, ← hg] at ab
  have bg (p) : b p * g p = b p := by simpa +contextual [Finset.sum_mul, mul_assoc, ab, hg] using congr($ba * b p)
  have ga (p) : g p * a p = a p := by simpa +contextual [Finset.mul_sum, ← mul_assoc, ab, hg] using congr(a p * $ba)
  have mρ (x i a) : Commute (m x) (ρ i a) := commute_spare (o x) ((sites i a).mono (by grind))
  have gρ (p i a) : Commute (g p) (ρ i a) := by rw [hg]; split; exacts [(mρ ..).mul_left ((good ..).2.2 ..), .zero_left _]
  obtain ⟨σ, comm⟩ : ∃ σ : A →+* K, ∀ p x, b p * ρ p.2 x = σ x * b p ∧ a p * σ x = ρ p.2 x * a p := by
    let f (x) := ∑ p ∈ s, b p * ρ p.2 x * a p
    have (p) (x : A) : b p * ρ p.2 x = f x * b p ∧ a p * f x = ρ p.2 x * a p := by
      constructor
      · conv_lhs => rw [← bg, (gρ ..).right_comm]
        simp +contextual [f, Finset.sum_mul, mul_assoc, ab, hg]
      · conv_rhs => rw [← ga, ← (gρ ..).left_comm]
        simp +contextual [f, Finset.mul_sum, ← mul_assoc, ab, hg]
    refine ⟨.mk' ⟨⟨f, by simpa [f]⟩, fun x y => ?_⟩ (by simp [f, mul_add, add_mul, Finset.sum_add_distrib]), this⟩
    exact .trans (Finset.sum_congr rfl fun p _ => by simp [← mul_assoc, (this p x).1]) (Finset.mul_sum ..).symm
  obtain ⟨T', sub', cT', on⟩ := (lies_pair on (lies_pi (x := fun k : ℕ × ℕ => m (x k.1 k.2)).2 fun _ => (o _).mono sdiff_subset)).exists_countable
  replace on := on.mono (subset_union_right (s := S))
  simp only [lies_prod] at on
  refine ⟨S ∪ T', σ, s.image Prod.snd, fun k i => b (k.unpair.1, i) * m (x k.unpair.1 k.unpair.2), c.union cT', subset_union_left, union_subset l sub',
    ⟨s, a, b, fun p => ⟨on.1.1.apply p, on.1.2.apply p⟩, ba, by simpa +contextual [ab, hg], by simp [ab, bg], comm⟩,
    fun k i => lies_mul (on.1.2.apply _) (on.2.apply k.unpair), fun k a i => by rw [(mρ ..).right_comm, (comm (_, i) a).1, mul_assoc], fun j l ξ k z => ?_⟩
  have this r (lt : r ∈ Finset.range (n j)) : m (v j * x j r) • ξ = 0 := inj j _ (stable j (off _) _ k) fun i f => by
    have ji := (mem (j, i)).2 ⟨l, f⟩
    have := congr(a (j, i) * $(z _ (Nat.pair_lt_pair_right j (Finset.mem_range.1 lt))))
    simpa [Finset.mul_sum, ← mul_assoc, ab, hg, ji, Finset.mem_image_of_mem Prod.snd ji, -Finset.mem_image, (me (v j) _ ji).commute.eq] using this
  rw [← one_smul K ξ, ← m.map_one, ← cover j l, map_sum, Finset.sum_smul]
  exact Finset.sum_eq_zero fun r lt => by rw [map_mul, mul_smul, this r lt, smul_zero]

variable {X : Variety K E d}

theorem Chart.fixed (c : Chart X) (D) : Fixed c.S (c.f.up (X.Γ D)) := fun g f ξ m => by
  obtain ⟨s, e, o⟩ := c.generators D
  exact smul_mem_of_span (fun ξ m => ((o ξ m).fixed f).symm ▸ e.le (Submodule.subset_span m)) (e.ge m)

theorem Chart.stable (c : Chart X) (D) {x : c.L} (l : Lies c.Sᶜ x) : ∀ ξ ∈ c.f.up (X.Γ D), x • ξ ∈ c.f.up (X.Γ D) := by
  obtain ⟨s, e, o⟩ := c.generators D
  refine e.ge.trans ((Submodule.span_le (p := .comap (each x) (c.f.up (X.Γ D)))).2 fun ξ m => Submodule.mem_comap.2 ?_)
  convert Submodule.smul_mem _ (.op x) (e.le (Submodule.subset_span m)) using 1
  exact funext fun i => (l.apart ((o ξ m).apply i) disjoint_compl_left).commute

theorem vol_nsmul (X : Variety K E d) {Q} (p : IsPolytope Q) (n : ℕ) : X.vol (n • Q) = n ^ d * X.vol Q := by
  simpa only [Rat.cast_natCast, Nat.cast_smul_eq_nsmul] using Variety.vol_smul X p n.cast_nonneg

variable (X) in
theorem exists_tight {Q} (p : IsPolytope Q) (V J : ℕ) :
    ∃ c : Chart X, X.vol Q ∈ Icc 1 (V : ℝ) → ∀ j ≤ J, c.f.Sees (j.pair ((j + 1) ^ d * V * 2 ^ (j + 1))) (X.Γ ((j + 1) • Q)) := by
  classical
  obtain ⟨c, pivots, sees⟩ := exists_chart X
  by_cases size : X.vol Q ∈ Icc 1 (V : ℝ); swap; exact ⟨c, (size · |>.elim)⟩
  choose k sees using sees
  obtain ⟨w, one, low⟩ : ∃ w : ℕ → ℝ, ∑ j ∈ .range (J + 1), w j = 1 ∧ ∀ j, 1 / 2 / 2 ^ j ≤ w j := by
    have pos : (0 : ℝ) < ∑ j ∈ .range (J + 1), 1 / 2 / 2 ^ j := by positivity
    exact ⟨_, (Finset.sum_div ..).symm.trans (div_self pos.ne'), fun j => le_div_self (by positivity) pos
      (sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_geometric_two' 1))⟩
  have pos j : 0 < w j := lt_of_lt_of_le (by positivity) (low j)
  have lies {j σ S} (h : Variety.IsAmbient (F := X.Lim) (K := UltraPower K Variety.late) (K' := c.L) j σ S) a : Lies (S ∪ range even) (σ a) :=
    image_univ ▸ h.lies (Nominal.lies a)
  obtain ⟨T, σ, F, π, few, le, sub, sum, on, comm, parts⟩ := exists_rows (N := fun j => c.f.up (X.Γ ((j + 1) • Q))) (n := fun j => (j + 1) ^ d * V * 2 ^ (j + 1))
    pivots c.ambient.countable c.ambient.subset (fun _ a => (lies c.ambient a).mono (union_subset_union_right _ Variety.disjoint_halves.subset_compl_right))
    (fun _ => c.f.fg (X.fg_Γ _)) (fun _ => c.fixed _) (fun _ => c.stable _) (fun _ => ⟨_, (sees _).seen⟩) one fun j l => by
      obtain ⟨a, b⟩ := size
      rw [(sees _).rank, X.Rk_Γ, vol_nsmul X p, ENNReal.toReal_ofReal (by positivity)]
      refine ⟨pos j, ((Finset.single_le_sum (fun j _ => (pos j).le) (Finset.mem_range.2 l)).trans one.le).trans
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) a), ?_⟩
      grw [b, ← low]; push_cast; exact le_of_eq (by field_simp; ring)
  have amb : Variety.IsAmbient c.j σ T := by
    obtain ⟨s, a, b, o, one, -, -, comm⟩ := sum
    have e x : σ x = ∑ p ∈ s, b p * c.σ x * a p := by simp [(comm _ x).1, mul_assoc, ← Finset.mul_sum, one]
    refine ⟨few, sub, fun x => ?_, fun p q x => ?_, fun m => ?_⟩
    · simp [e, c.ambient.const, ((Variety.lies_ev _).apart ((o _).1.mono sub) Variety.disjoint_halves).commute.right_comm, ← Finset.sum_mul, one]
    · simp [e, Finset.smul_sum, (o _).1.fixed q, (o _).2.fixed q, c.ambient.smul p fun _ m => q _ (le m)]
    · exact e _ ▸ lies_sum fun p _ => lies_mul (lies_mul ((o p).2.mono le_sup_left) ((c.ambient.lies m).mono (union_subset_union_left _ le))) ((o p).1.mono le_sup_left)
  obtain ⟨P, e⟩ : ∃ P : Module.End c.Lᵐᵒᵖ (ℕ → c.L), ∀ ξ k, P ξ k = ∑ i ∈ F, π k i * ξ i := ⟨.pi fun k => ∑ i ∈ F, π k i • .proj i, by simp⟩
  let f : Semi _ c.L X.Amb := ⟨c.f.ψ, P.toAddMonoidHom.comp c.f.Φ, fun a x => (congrArg P (c.f.semi a x)).trans (P.map_smul ..)⟩
  have up Y : f.up Y = (c.f.up Y).map P := by rw [Semi.up, Semi.up, Submodule.map_span, image_image]; rfl
  refine ⟨⟨c.L, c.j, σ, T, amb, fun v => ((c.diffuse v).mono le).sum sum sub ((lies c.ambient _).mono (union_subset_union_left _ le)) (lies amb _), f,
    fun s ξ => funext fun k => by simp [f, c.comm, e, ← mul_assoc, comm, Finset.mul_sum], fun D => ?_⟩, fun _ j l => ?_⟩
  · obtain ⟨s, k, o⟩ := c.generators D
    exact ⟨s.image P, by rw [up, ← k, Finset.coe_image, Submodule.span_image], Finset.forall_mem_image.2 fun ξ m => lies_pi.2 fun k =>
      e ξ k ▸ lies_sum fun i _ => lies_mul (on k i) (((o ξ m).apply i).mono le)⟩
  replace parts := parts j (by omega)
  refine f.sees_of_seen (X.fg_Γ _) ?_ ?_ <;> rw [up]
  · rw [Rk.map_bot, ← Rk.self_inf, ← (sees _).rank]
    exact congrArg _ (bot_unique fun ξ m => parts ξ m.1 fun k _ => (e ξ k).symm.trans (congrFun m.2 k))
  · rintro _ ⟨ξ, m, rfl⟩ z
    rw [parts ξ m fun k l => (e ξ k).symm.trans (z k (Finset.mem_range.2 l)), map_zero]

end FormsAsCovers.Near.Lift
