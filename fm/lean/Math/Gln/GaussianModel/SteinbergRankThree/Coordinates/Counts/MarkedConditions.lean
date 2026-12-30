import Gln.GaussianModel.MaassForms.AdicConstants.Calculus
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic
open Fintype (card)

variable {σ : Scale} {F : Type} [NontriviallyNormedField F] {K K' : Lin} [Tensor K] [Complete K] [Tensor K'] [Complete K'] (𝒜 : Adic σ F K)
  {ι κ : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] {J J' : Type*}

def solve (R : Chart ι) (P : J → Cond F ι) (Y : J → K.Sub Unit) (s : Set J) : K.Sub Unit := 𝒜.top R ⊓ ⨅ a ∈ s, 𝒜.ker R (P a) ⊔ Y a

def portion (P : J → Cond F ι) (Y : J → K.Sub Unit) (s : Set J) : ℝ :=
  sSup {r | ∃ R : Chart ι, (∀ a ∈ s, On (↑R.sites)ᶜ (Y a)) ∧ rk (solve 𝒜 R P Y s) / rk (𝒜.top R) = r}

variable (ι) in
structure HasSize (d : σ → ℕ) (p : ℝ) : Prop where
  poly : σ.Poly fun i => card (ι i)
  tendsto : Tendsto (fun i => (card (ι i) / d i : ℝ)) σ.𝒰 (𝓝 p)

variable (κ) in
def Each (P : Cond F ι) : Cond F fun i => ι i × κ i := fun x => ∀ c : ∀ i, κ i, P fun i u => x i (u, c i)

variable {P P' : J → Cond F ι} {Q : J → Cond F κ} {Y Y' : J → K.Sub Unit} {s t : Set J} {d e : σ → ℕ} {p q : ℝ} {R : Chart ι}

theorem HasSize.nonneg (h : HasSize ι d p) : 0 ≤ p := ge_of_tendsto' h.tendsto fun _ => by positivity

theorem HasSize.nonempty (h : HasSize ι d p) (hp : 0 < p) : ∀ᶠ i in σ.𝒰, Nonempty (ι i) :=
  (h.tendsto.eventually_const_lt hp).mono fun i l => not_isEmpty_iff.1 fun _ => by simp at l

theorem HasSize.self (h : σ.Poly fun i => card (ι i)) (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) : HasSize ι (fun i => card (ι i)) 1 :=
  ⟨h, tendsto_const_nhds.congr' (n.mono fun _ _ => by simp)⟩

theorem HasSize.prod (h : HasSize ι d p) (k : HasSize κ e q) : HasSize (fun i => ι i × κ i) (fun i => d i * e i) (p * q) :=
  ⟨by simpa using h.poly.mul k.poly, by simpa [mul_div_mul_comm] using h.tendsto.mul k.tendsto⟩

theorem HasSize.sum (h : HasSize ι d p) (k : HasSize κ d q) : HasSize (fun i => ι i ⊕ κ i) d (p + q) :=
  ⟨by simpa using h.poly.add k.poly, by simpa [add_div] using h.tendsto.add k.tendsto⟩

theorem HasSize.congr (h : HasSize ι d p) (k : ∀ᶠ i in σ.𝒰, d i = e i) : HasSize ι e p :=
  ⟨h.poly, h.tendsto.congr' (k.mono fun _ k => by simp only [k])⟩

theorem le_solve {X} : X ≤ solve 𝒜 R P Y s ↔ X ≤ 𝒜.top R ∧ ∀ a ∈ s, X ≤ 𝒜.ker R (P a) ⊔ Y a := by simp [solve]

theorem solve_anti (h : t ⊆ s) : solve 𝒜 R P Y s ≤ solve 𝒜 R P Y t := inf_le_inf_left _ (biInf_mono h)

@[simp] theorem solve_empty : solve 𝒜 R P Y ∅ = 𝒜.top R := by simp [solve]

theorem solve_insert (a) : solve 𝒜 R P Y (insert a s) = solve 𝒜 R P Y s ⊓ (𝒜.ker R (P a) ⊔ Y a) := by
  rw [solve, iInf_insert, solve, inf_assoc, inf_comm (_ ⊔ _)]

theorem mem_solve (hs : s.Finite) {x} : x ∈ solve 𝒜 R P Y s ↔ x ∈ 𝒜.top R ∧ ∀ a ∈ s, x ∈ 𝒜.ker R (P a) ⊔ Y a := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | insert _ _ h => rw [solve_insert, Lin.Sub.mem_inf, h, Set.forall_mem_insert]; tauto

theorem portion_image (f : J' → J) (s : Set J') : portion 𝒜 P Y (f '' s) = portion 𝒜 (fun a => P (f a)) (fun a => Y (f a)) s := by
  simp only [portion, solve, iInf_image, Set.forall_mem_image]

theorem null_each {α β : σ → Type*} [∀ i, Nonempty (β i)] {x : ∀ i, α i × β i → F} :
    Null x ↔ ∀ c : ∀ i, β i, Null fun i u => x i (u, c i) := by
  refine ⟨fun h c => h.comp _, fun h C => ?_⟩
  have k (i) : ∃ c, (∀ u, ‖x i (u, c)‖ ≤ Real.exp (C * σ.N i)) → ∀ p, ‖x i p‖ ≤ Real.exp (C * σ.N i) := by
    by_cases! n : ∀ p, ‖x i p‖ ≤ Real.exp (C * σ.N i)
    · exact ⟨Classical.ofNonempty, fun _ => n⟩
    · obtain ⟨p, n⟩ := n; exact ⟨p.2, fun h => (n.not_ge (h p.1)).elim⟩
  choose c k using k
  exact (h c C).mono k

variable [IsUltrametricDist F]

theorem exists_chart_off (h : σ.Poly fun i => card (ι i)) (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) (hs : s.Finite) (Y : J → K.Sub Unit) {S : Set Site}
    (c : S.Countable) : ∃ R : Chart ι, Disjoint S R.sites ∧ 𝒜.top R = ⊤ ∧ ∀ a ∈ s, On (↑R.sites)ᶜ (Y a) := by
  have := hs.to_subtype
  obtain ⟨T, t, o⟩ := exists_on_family fun a : s => Y a
  obtain ⟨R, d, e⟩ := 𝒜.exists_chart h n (c.union t)
  rw [Set.disjoint_union_left] at d
  exact ⟨R, d.1, e, fun a m => On.compl (o ⟨a, m⟩) d.2.symm⟩

theorem portion_nonneg : 0 ≤ portion 𝒜 P Y s := Real.sSup_nonneg fun _ ⟨_, _, e⟩ => e ▸ div_nonneg (rk_nonneg _) (rk_nonneg _)

theorem portion_le_one : portion 𝒜 P Y s ≤ 1 :=
  Real.sSup_le (fun _ ⟨_, _, e⟩ => e ▸ div_le_one_of_le₀ (rk_mono inf_le_left) (rk_nonneg _)) zero_le_one

theorem portion_of_empty (h : ¬∀ᶠ i in σ.𝒰, Nonempty (ι i)) : portion 𝒜 P Y s = 0 := by
  refine (portion_nonneg 𝒜).antisymm' (Real.sSup_nonpos fun _ ⟨R, _, e⟩ => ?_)
  have : rk (𝒜.top R) = 0 := tendsto_nhds_unique (𝒜.tendsto_top R) (tendsto_const_nhds.congr' ((Ultrafilter.eventually_not.2 h).mono fun i n => by
    have := not_nonempty_iff.1 n; simp))
  simp [← e, this]

theorem solve_congr (h : ∀ a ∈ s, ∀ x, Moderate x → (P a x ↔ P' a x)) (R : Chart ι) : solve 𝒜 R P Y s = solve 𝒜 R P' Y s := by
  rw [solve, solve, biInf_congr fun a m => congrArg (· ⊔ Y a) (𝒜.ker_congr R (h a m))]

theorem portion_congr (h : ∀ a ∈ s, ∀ x, Moderate x → (P a x ↔ P' a x)) : portion 𝒜 P Y s = portion 𝒜 P' Y s := by
  simp only [portion, solve_congr 𝒜 h]

theorem on_solve {S : Set Site} (h : ↑R.sites ⊆ S) (o : ∀ a ∈ s, On S (Y a)) : On S (solve 𝒜 R P Y s) :=
  (On S).inf (On.mono (𝒜.on_top R) h) (on_iInf fun a => on_iInf fun m => (On S).sup (On.mono (𝒜.on_ker R _) h) (o a m))

theorem perm_solve (g : Equiv.Perm Site) : perm g (solve 𝒜 R P Y s) = solve 𝒜 (R.move g) P (fun a => perm g (Y a)) s := by
  simp [solve, (perm g).map_iInf, perm_top, perm_ker]

theorem map_solve (j : SitedFieldEmbedding K K') : j (solve 𝒜 R P Y s) = solve (𝒜.map j) R P (fun a => j (Y a)) s := by
  simp [solve, j.toEmb.map_iInf, Adic.map_top, map_ker']

theorem portion_map (j : SitedFieldEmbedding K K') : portion (𝒜.map j) P (fun a => j (Y a)) s = portion 𝒜 P Y s := by
  simp [portion, ← map_solve, ← Adic.map_top]

theorem portion_perm (g : Equiv.Perm Site) : portion 𝒜 P (fun a => perm g (Y a)) s = portion 𝒜 P Y s := by
  have k (g : Equiv.Perm Site) (Y : J → K.Sub Unit) (r) :
      (∃ R : Chart ι, (∀ a ∈ s, On (↑R.sites)ᶜ (Y a)) ∧ rk (solve 𝒜 R P Y s) / rk (𝒜.top R) = r) →
      ∃ R : Chart ι, (∀ a ∈ s, On (↑R.sites)ᶜ (perm g (Y a))) ∧ rk (solve 𝒜 R P (fun a => perm g (Y a)) s) / rk (𝒜.top R) = r :=
    fun ⟨R, o, e⟩ => ⟨R.move g, fun a m => by simpa [on_perm] using o a m, by simpa [← perm_solve, ← perm_top] using e⟩
  exact congrArg sSup (Set.ext fun r => ⟨fun h => by simpa using k g⁻¹ _ r h, k g Y r⟩)

section
variable {a : ∀ i, Matrix (ι i) (ι i) F} {Z : K.Sub Unit} {x : Unit → K.M}

theorem mem_ker_sup (b : Bounded a) (o : On (↑R.sites)ᶜ Z) (m : x ∈ 𝒜.top R) : x ∈ 𝒜.ker R (Kills a) ⊔ Z ↔ 𝒜.op R a x ∈ Z := by
  classical
  rw [𝒜.ker_kills R b, Lin.Sub.mem_sup]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    have : 𝒜.op R a u = 0 := by simpa using (Lin.Sub.mem_inf.1 hu).2
    simpa [this] using 𝒜.op_mem R a o hv
  · intro h
    have : 𝒜.op R a x ∈ (𝒜.op R a).image Z := by rw [image_of_indep (On.indep_compl (𝒜.on_op R a) o)]; simpa using h
    obtain ⟨y, hy, e⟩ := Lin.Map.mem_image.1 this
    refine ⟨x - 𝒜.op R (fun _ => 1) y, Lin.Sub.mem_inf.2 ⟨sub_mem m (𝒜.op_mem_top ..), ?_⟩, _, 𝒜.op_mem R _ o hy, sub_add_cancel ..⟩
    simp [𝒜.op_op R b .one, e]

theorem op_mem_ker_sup {C : Cond F ι} (h : IsCond C) (b : Bounded a) (o : On (↑R.sites)ᶜ Z) (m : x ∈ 𝒜.top R) :
    𝒜.op R a x ∈ 𝒜.ker R C ⊔ Z ↔ x ∈ (𝒜.ker R fun x => C fun i => (a i).mulVec (x i)) ⊔ Z := by
  obtain ⟨c, bc, e⟩ := h
  rw [𝒜.ker_congr R e, mem_ker_sup 𝒜 bc o (𝒜.op_mem_top ..), 𝒜.op_op R bc b, ← mem_ker_sup 𝒜 (bc.mul b) o m,
    𝒜.ker_congr R fun x m => e _ (b.moderate m)]
  unfold Kills; simp only [Matrix.mulVec_mulVec]

end

omit [Complete K] in
theorem rk_sub_le_of_map (f : K.Map Unit Unit) {X X' Z Z' : K.Sub Unit} (l : Z' ≤ Z) (h : ∀ x ∈ X, f x ∈ Z) (k : ∀ x ∈ X, f x ∈ Z' → x ∈ X') :
    rk X - rk X' ≤ rk Z - rk Z' := by
  have a : X ⊓ f.preimage Z' ≤ X' := fun x m => by simp only [Lin.Sub.mem_inf, Lin.Map.mem_preimage] at m; exact k x m.1 m.2
  grw [← a, ← excess_eq_rank_sub_rank_inf₂, ← excess_of_ge₂ l, ← f.excess_preimage_le₄ Z Z']
  exact excess_mono₃ (fun x m => Lin.Map.mem_preimage.2 (h x m)) le_rfl

theorem rk_solve_le_comp {a : ∀ i, Matrix (ι i) (ι i) F} (b : Bounded a) (hs : s.Finite) (hP : ∀ a ∈ s, IsCond (P a))
    (o : ∀ a ∈ s, On (↑R.sites)ᶜ (Y a)) : rk (solve 𝒜 R P Y s) ≤ rk (solve 𝒜 R (fun j x => P j fun i => (a i).mulVec (x i)) Y s) := by
  rw [← sub_le_sub_iff_left (rk (𝒜.top R))]
  refine rk_sub_le_of_map (𝒜.op R a) inf_le_left (fun _ _ => 𝒜.op_mem_top ..) fun x m h => ?_
  rw [mem_solve 𝒜 hs] at h ⊢
  exact ⟨m, fun j n => (op_mem_ker_sup 𝒜 (hP j n) b (o j n) m).1 (h.2 j n)⟩

section
variable [∀ i, DecidableEq (κ i)] {R' : Chart κ} {b : J → ∀ i, Matrix (ι i) (ι i) F}
open scoped Kronecker

theorem rk_solve_tens (d : Disjoint R.sites R'.sites) (hb : ∀ a ∈ s, Bounded (b a)) (o : ∀ a ∈ s, On (↑R'.sites)ᶜ (Y a)) :
    rk (solve 𝒜 (R.tens R' d) (fun a => Kills fun i => b a i ⊗ₖ (1 : Matrix (κ i) (κ i) F)) Y s) =
      rk (solve 𝒜 R (fun a => Kills (b a)) Y s) * rk (𝒜.top R') := by
  have d' : (R.sites : Set Site) ⊆ (↑R'.sites)ᶜ := (Finset.disjoint_coe.2 d).subset_compl_right
  rw [← (On.indep_compl (𝒜.on_top R') (on_solve 𝒜 d' o)).symm.rk_inf]
  congr 1
  refine eq_of_forall_le_iff fun X => ?_
  simp only [le_inf_iff, le_solve, top_tens]
  rw [and_right_comm (b := ∀ _, _)]
  refine and_congr_right fun l => forall₂_congr fun a m => ?_
  rw [𝒜.ker_left R R' d (hb a m)]
  refine ⟨fun h => h.trans (sup_le_sup_right inf_le_left _), fun h => (le_inf h l.2).trans ?_⟩
  rw [(On.indep_compl (𝒜.on_top R') (On.mono (𝒜.on_ker R _) d')).symm.sup_inf (On.indep_compl (𝒜.on_top R') (o a m)).symm]
  exact sup_le_sup_left inf_le_left _

omit [IsUltrametricDist F] in
theorem each_iff [∀ i, Nonempty (κ i)] {P : Cond F ι} {a : ∀ i, Matrix (ι i) (ι i) F} (e : ∀ x, Moderate x → (P x ↔ Kills a x)) (x) (m : Moderate x) :
    Each κ P x ↔ Kills (fun i => a i ⊗ₖ (1 : Matrix (κ i) (κ i) F)) x := by
  rw [Kills, null_each]
  refine forall_congr' fun c => (e _ (m.comp _)).trans (iff_of_eq (congrArg Adic.Null ?_))
  ext i u
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

end

theorem isCond_each [∀ i, Nonempty (κ i)] {P : Cond F ι} (h : IsCond P) : IsCond (Each κ P) := by
  classical
  obtain ⟨a, b, e⟩ := h
  exact (isCond_kills (b.kronecker .one)).congr fun x m => (each_iff e x m).symm

theorem rk_solve_mul_le {R' : Chart ι} (d : Disjoint R.sites R'.sites) (hs : s.Finite) (hP : ∀ a ∈ s, IsCond (P a))
    (o : ∀ a ∈ s, On (↑R.sites)ᶜ (Y a)) (o' : ∀ a ∈ s, On (↑R'.sites)ᶜ (Y a)) :
    rk (solve 𝒜 R P Y s) * rk (𝒜.top R') ≤ rk (solve 𝒜 R' P Y s) * rk (𝒜.top R) := by
  classical
  choose! b hb e using hP
  rw [solve_congr 𝒜 e, solve_congr 𝒜 e, ← rk_solve_tens 𝒜 d hb o', ← rk_solve_tens 𝒜 d.symm hb o]
  refine (rk_solve_le_comp 𝒜 (bounded_incl (E := F) fun i => (Equiv.prodComm (ι i) (ι i)).toEmbedding).transpose hs
    (fun a m => isCond_kills ((hb a m).kronecker .one)) fun a m => by simpa using On.inter (o a m) (o' a m)).trans_eq ?_
  simp only [solve, 𝒜.ker_tens_comm R R' d, top_tens, inf_comm (𝒜.top R), incl_transpose_mulVec]; rfl

theorem rk_solve (hs : s.Finite) (hP : ∀ a ∈ s, IsCond (P a)) (o : ∀ a ∈ s, On (↑R.sites)ᶜ (Y a)) :
    rk (solve 𝒜 R P Y s) = rk (𝒜.top R) * portion 𝒜 P Y s := by
  obtain z | z := (rk_nonneg (𝒜.top R)).eq_or_lt'
  · rw [z, zero_mul]; exact ((rk_mono inf_le_left).trans z.le).antisymm (rk_nonneg _)
  rw [mul_comm, ← div_eq_iff z.ne']
  symm
  refine IsGreatest.csSup_eq ⟨⟨R, o, rfl⟩, ?_⟩
  rintro _ ⟨R', o', rfl⟩
  have := hs.to_subtype
  obtain ⟨S, l, c, y⟩ := On.exists_countable_family fun a : s => o' a a.2
  obtain ⟨g, f, d⟩ := exists_copy c R'.sites.countable_toSet R.sites.countable_toSet (Set.subset_compl_iff_disjoint_right.1 l)
  have e (a) (m : a ∈ s) : perm g (Y a) = Y a := On.fixed (y ⟨a, m⟩) f
  have k := rk_solve_mul_le 𝒜 (R := R'.move g) (R' := R) (by simpa [← Finset.disjoint_coe] using d.symm) hs hP
    (fun a m => by rw [← e a m]; simpa [on_perm] using o' a m) o
  rw [show solve 𝒜 (R'.move g) P Y s = perm g (solve 𝒜 R' P Y s) by
    rw [perm_solve, solve, solve, biInf_congr fun a m => congrArg (𝒜.ker (R'.move g) (P a) ⊔ ·) (e a m)], ← perm_top] at k
  refine div_le_of_le_mul₀ (rk_nonneg _) (div_nonneg (rk_nonneg _) z.le) ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ z]; simpa using k

theorem portion_each [∀ i, Nonempty (κ i)] (hι : σ.Poly fun i => card (ι i)) (hκ : σ.Poly fun i => card (κ i)) (hs : s.Finite)
    (hP : ∀ a ∈ s, IsCond (P a)) : portion 𝒜 (fun a => Each κ (P a)) Y s = portion 𝒜 P Y s := by
  classical
  by_cases n : ∀ᶠ i in σ.𝒰, Nonempty (ι i); swap
  · rw [portion_of_empty 𝒜 n, portion_of_empty 𝒜 fun h => n (h.mono fun _ h => h.map Prod.fst)]
  obtain ⟨R, -, t, o⟩ := exists_chart_off 𝒜 hι n hs Y Set.countable_empty
  obtain ⟨R', d, t', o'⟩ := exists_chart_off 𝒜 hκ (.of_forall ‹_›) hs Y R.sites.countable_toSet
  rw [Finset.disjoint_coe] at d
  have k := rk_solve 𝒜 (R := R.tens R' d) (Y := Y) hs (fun a m => isCond_each (hP a m)) fun a m => by simpa using On.inter (o a m) (o' a m)
  have k' := rk_solve 𝒜 hs hP o
  choose! b hb e using hP
  rw [solve_congr 𝒜 fun a m => each_iff (e a m), rk_solve_tens 𝒜 d hb o', ← solve_congr 𝒜 e, k', top_tens, t, t'] at k
  simpa using k.symm

theorem portion_empty (h : σ.Poly fun i => card (ι i)) (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) : portion 𝒜 P Y ∅ = 1 := by
  obtain ⟨R, -, t, o⟩ := exists_chart_off 𝒜 h n Set.finite_empty Y Set.countable_empty
  simpa [t] using (rk_solve 𝒜 (P := P) Set.finite_empty nofun o).symm

end SteinbergRankThree.Coordinates
