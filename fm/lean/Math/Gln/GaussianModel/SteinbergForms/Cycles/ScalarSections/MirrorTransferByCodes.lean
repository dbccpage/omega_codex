import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.ReedSolomonCode

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function SteinbergForms.Cube

variable {Ω : Lin} [Tensor Ω] {I Z ι : Type} [Finite ι] {U : Z → Set Site} {N : Z → Ω.Sub Unit} {X : Ω.Sub ι}

def share [Fintype Z] (N : Z → Ω.Sub Unit) (X : Ω.Sub ι) : ℝ := rk (X ⊓ (univ.inf N).pow ι) / rk (univ.inf N)

namespace Room

variable (h : Room U N)
include h

theorem comp {f : I → Z} (inj : Injective f) : Room (fun i => U (f i)) fun i => N (f i) :=
  ⟨fun _ => h.countable _, h.disjoint.comp_of_injective inj, fun _ => h.on_space _⟩

theorem off {s : Finset Z} {z} (n : z ∉ s) : On (U z)ᶜ (s.inf N) := Class.finsetInf _ fun y m => On.compl (h.on_space y) (h.disjoint (by grind))

theorem rk_inf_pow {s : Finset Z} (o : ∀ z ∈ s, On (U z)ᶜ X) : rk (X ⊓ (s.inf N).pow ι) = rk X * ∏ z ∈ s, rk (N z) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons z s n ih =>
    rw [forall_mem_cons] at o
    rw [inf_cons, inf_comm (N z), pow_inf, ← inf_assoc, GaussianFoundations.rk_inf_pow (by sites [o.1, h.off n, h.on_space z]), ih o.2, prod_cons]; ring

theorem rk_inf (s : Finset Z) : rk (s.inf N) = ∏ z ∈ s, rk (N z) := by simpa using h.rk_inf_pow (X := (⊤ : Ω.Sub Unit)) (s := s) (by simp)

variable [Fintype Z]

theorem share_comp [Fintype I] (pos : ∀ z, 0 < rk (N z)) {f : I → Z} (inj : Injective f) (o : ∀ z ∉ Set.range f, On (U z)ᶜ X) :
    share N X = share (fun i => N (f i)) X := by
  classical
  have e : univ.inf N = univ.inf (fun i => N (f i)) ⊓ (univ.image f)ᶜ.inf N := by
    rw [← union_compl (univ.image f), inf_union, inf_image]; rfl
  rw [share, h.rk_inf, e, pow_inf, ← inf_assoc, h.rk_inf_pow, ← prod_mul_prod_compl (univ.image f), mul_div_mul_right _ _ (prod_pos fun z _ => pos z).ne',
    prod_image inj.injOn, ← (h.comp inj).rk_inf, share]
  exact fun z m => Class.inf _ (o z (by simpa using m)) (Class.pow _ (by simpa only [inf_image] using! h.off (mem_compl.1 m)))

theorem rk_section {z G} (l : G ≤ N z) (g : On (U z) G) {κ} (r : rk G = κ * rk (N z)) (o : On (U z)ᶜ X) :
    rk (X ⊓ (univ.inf N).pow ι ⊓ G.pow ι) = κ * rk (X ⊓ (univ.inf N).pow ι) := by
  classical
  have a := h.off (notMem_erase z univ); have b := h.on_space z
  rw [← insert_erase (mem_univ z), inf_insert, inf_comm (N z), pow_inf, ← inf_assoc, inf_assoc _ _ (G.pow ι), ← pow_inf (N z), inf_of_le_right l,
    GaussianFoundations.rk_inf_pow (Q := G) (by sites), GaussianFoundations.rk_inf_pow (Q := N z) (by sites), r, mul_left_comm]

end Room

omit [Tensor Ω] in
theorem pi_inf_cond {n} (J : Fin n → Ω.Sub ι) (C) (x : I → Ω.Sub Unit) (p : ι → Finset I) :
    Lin.Sub.pi J ⊓ C ⊓ cond x (fun a => p a.2) = Lin.Sub.pi (fun b => J b ⊓ cond x p) ⊓ C := by
  ext; simp [forall_and, and_right_comm]

variable [Complete Ω] [Fintype Z] [Fintype I] [DecidableEq I] {n : ℕ}

theorem eventually_le_code (h : Room U N) {U₀ N₀} {r : I → ℝ} (h₀ : Room U₀ N₀) {i κ} (hi : κ ≤ 1) {z : Option (Fin n) → Z} (inj : Injective z)
    (e : U (z none) = U₀ i ∧ N (z none) = N₀ i ∧ r i = κ * rk (N₀ i)) (d : ∀ j ≠ i, ∀ b, Disjoint (U (z b)) (U₀ j)) {Y : Option (Fin n) → Ω.Sub ι}
    (o : ∀ b, On (U (z (some b)))ᶜ (Y none))
    (sym : ∀ b, ∃ g : Equiv.Perm Site, (∀ s, (∀ c, s ∉ U (z c)) → g s = s) ∧ perm g (univ.inf N) = univ.inf N ∧ perm g (Y none) = Y (some b))
    (p : ι → Finset I) {ε} (pos : 0 < ε) : ∀ᶠ x : Choice U₀ N₀ r in Choice.general ⊤, n * rk (Y none ⊓ cond x.sub p ⊓ (univ.inf N).pow ι) ≤
      rk (Lin.Sub.pi (fun b => Y (some b)) ⊓ ker (checks n ⌊(1 - κ) * n⌋₊ (i ∈ p ·)) ⊓ cond x.sub (fun a => (p a.2).erase i) ⊓ (univ.inf N).pow _) +
        n * ε := by
  classical
  obtain ⟨W, T, w, t, b⟩ : ∃ W T : Ω.Sub Unit, (∀ c, On (U (z c))ᶜ W) ∧ On (⋃ b, U (z (some b))) T ∧ univ.inf N = W ⊓ N₀ i ⊓ T :=
    ⟨(univ.image z)ᶜ.inf N, univ.inf fun b => N (z (some b)), fun c => h.off (by simp),
      Class.finsetInf _ fun b _ => On.mono (h.on_space _) (Set.subset_iUnion_of_subset b le_rfl), by
      rw [← e.2.1, ← union_compl (univ.image z), inf_union, inf_comm, inf_assoc, inf_image]; congr 1; ext; simp [Option.forall]⟩
  obtain ⟨R, cR, oR⟩ := exists_on W
  filter_upwards [Choice.eventually_hall (k := ⊤) (J := Y none ⊓ (W ⊓ N₀ i).pow ι) trivial pos, Choice.eventually_fresh cR,
    Choice.eventually_fresh (Set.countable_iUnion h.countable)] with x H fR f
  simp only [Set.disjoint_iUnion_left] at f
  rw [pi_inf_cond _ _ x.sub fun a => (p a).erase i, cond_erase _ p i, ← inf_assoc]
  have x₁ : On (U₀ i ∪ x.spare i)ᶜ (cond x.sub fun a => (p a).erase i) := cond_mem _ fun _ j m => x.off h₀ (ne_of_mem_erase m)
  have x₂ (c) : On (U (z c))ᶜ (cond x.sub fun a => (p a).erase i) :=
    cond_mem _ fun _ j m => On.compl (x.on_sub j) ((d j (ne_of_mem_erase m) c).union_right (f j _))
  generalize (cond x.sub fun a => (p a).erase i) = X at x₁ x₂
  obtain ⟨A, oA, k⟩ := H i x₁ (i ∈ p ·) (inf_le_of_left_le (inf_le_of_right_le ((pow_inf ..).trans_le (inf_le_of_right_le (pow_le_comap ..)))))
  have oN (b) : On (U (z (some b)))ᶜ (N₀ i) := e.2.1 ▸ On.compl (h.on_space _) (h.disjoint (inj.ne nofun))
  have oK (b) : On (U (z (some b)))ᶜ (Y none ⊓ (W ⊓ N₀ i).pow ι ⊓ X) := Class.inf _ (Class.inf _ (o b) (Class.pow _ (Class.inf _ (w _) (oN b)))) (x₂ _)
  replace oA : ∀ c, On (U (z c))ᶜ A
    | none => e.1 ▸ On.mono (oA _ (on_univ _)) fun _ m => m.2
    | some b => On.mono (oA _ (oK b)) fun _ m => m.1
  have mul {K : Ω.Sub ι} (k : ∀ b, On (U (z (some b)))ᶜ K) : rk (K ⊓ T.pow ι) = rk K * rk T :=
    rk_inf_pow (On.indep_compl t (Set.compl_iUnion _ ▸ On.iInter k)).symm
  have mul' {K : Ω.Sub ι} (k : ∀ b, On (U (z (some b)))ᶜ K) :
      rk (Y none ⊓ X ⊓ K ⊓ (univ.inf N).pow ι) = rk (Y none ⊓ (W ⊓ N₀ i).pow ι ⊓ X ⊓ K) * rk T := by
    rw [← mul fun b => Class.inf _ (oK b) (k b), b, pow_inf _ T]; ac_rfl
  have l := le_code (B := univ.inf N) (J := fun b => Y (some b) ⊓ X) ⌊(1 - κ) * n⌋₊ (i ∈ p ·) A
  rw [sum_congr rfl (g := fun _ => rk (Y none ⊓ X ⊓ A.comap (mask (i ∈ p ·)) ⊓ (univ.inf N).pow ι)) fun b _ => ?_] at l
  swap
  · obtain ⟨g, fix, u, v⟩ := sym b
    have fix {K : Ω.Sub ι} (k : ∀ c, On (U (z c))ᶜ K) : perm g K = K := On.fixed (On.iInter k) (by simpa using fix)
    rw [← (perm g).rk_eq (Y none ⊓ _ ⊓ _ ⊓ _)]; simp only [Hom.map_inf, Hom.map_comap, Lax.map_pow, u, v, fix oA, fix x₂]
  rw [sum_const, card_fin, nsmul_eq_mul, mul' fun b => Class.comap _ (oA _)] at l
  rw [mul' fun b => Class.comap _ (Class.pow _ (On.compl (x.on_sub i) ((e.1 ▸ h.disjoint (inj.ne nofun) : Disjoint _ (U₀ i)).union_right (f i _))))]
  have a : rk (A ⊓ (univ.inf N).pow ι) ≤ rk A * rk (N₀ i) * rk T := by
    rw [← rk_inf_pow (On.indep_compl (h₀.on_space i) (e.1 ▸ oA none)).symm, ← mul fun b => Class.inf _ (oA _) (Class.pow _ (oN b)), b, inf_assoc A,
      ← pow_inf]
    gcongr; exact inf_le_right
  have c₀ : 0 ≤ (1 - κ) * n := by bound
  grw [mul_le_mul (Nat.floor_le c₀) a (rk_nonneg _) c₀] at l
  rw [x.rk_sub, e.2.2] at k
  linear_combination l + (n : ℝ) * mul_le_mul_of_nonneg_right k (rk_nonneg T) + n * ε * rk_le_one T

variable {G : DimGroup} {P W J : Type} [MulAction G P] [Fintype W] {E : J → Lin} [∀ j, Tensor (E j)] [∀ j, Complete (E j)] [∀ j, IsAddTorsionFree (E j).M]
  {Q : J → Type} [∀ j, MulAction G (Q j)] {R : Frames Ω G P} {S : ∀ j, Variety (E j) G (Q j)} {T : W → Frame Ω G P} (M : R.Mirror S T)

theorem eventually_share_le {U' : J → Z → Set Site} {N' x' : ∀ j, Z → (E j).Sub Unit} (h : Room U N) (h' : ∀ j, Room (U' j) (N' j))
    (pos : 0 < rk (univ.inf N)) (lim : ∀ {ι : Type} [Finite ι] {X} {Y : Ω.Sub ι}, M.Parallel X Y → Tendsto (fun j => share (N' j) (X j)) M.filter (𝓝 (share N Y)))
    {z : I → Option (Fin n) → Z} (inj : Injective2 z) {U₀ N₀} {r κ : I → ℝ} (e : ∀ i, U (z i none) = U₀ i ∧ N (z i none) = N₀ i ∧ r i = κ i * rk (N₀ i))
    (lo : 0 ≤ κ) (hi : κ ≤ 1) (sec : ∀ j i b, x' j (z i b) ≤ N' j (z i b) ∧ On (U' j (z i b)) (x' j (z i b)) ∧ rk (x' j (z i b)) = κ i * rk (N' j (z i b)))
    {g : I → Fin n → Equiv.Perm Site} (fix : ∀ i b, (∀ s, (∀ c, s ∉ U (z i c)) → g i b s = s) ∧ perm (g i b) (univ.inf N) = univ.inf N)
    {δ : ℝ} (δ₀ : 0 < δ) (big : 1 + n ≤ (δ * n) ^ 2) (s : Finset I) {X : (I → Option (Fin n)) → ∀ j, (E j).Sub ι} {Y : _ → Ω.Sub ι}
    (par : ∀ a, M.Parallel (X a) (Y a)) (off : ∀ a, ∀ i ∈ s, ∀ b ≠ a i, On (U (z i b))ᶜ (Y a) ∧ ∀ j, On (U' j (z i b))ᶜ (X a j))
    (sym : ∀ a, ∀ i ∈ s, ∀ b, a i = none → perm (g i b) (Y a) = Y (update a i (some b))) {p : ι → Finset I} (sub : ∀ a, p a ⊆ s) {c c' : ℝ}
    (le : ∀ a, ∀ᶠ j in M.filter, share (N' j) (X a j ⊓ cond (fun i => x' j (z i (a i))) p) ≤ c) (lt : c + #s * δ * Nat.card ι < c') :
    ∀ᶠ x : Choice U₀ N₀ r in Choice.general ⊤, share N (Y (fun _ => none) ⊓ cond x.sub p) ≤ c' := by
  have := M.neBot
  have n₀ : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; norm_num at big))
  have h₀ : Room U₀ N₀ := by simpa only [e] using h.comp (inj.left none)
  induction s using Finset.induction generalizing ι c c' with
  | empty =>
    have top {L : Lin} (x : I → L.Sub Unit) : cond x p = ⊤ := by ext; simp [subset_empty.1 (sub _)]
    simp only [top, inf_top_eq] at le ⊢
    exact .of_forall fun _ => (le_of_tendsto (lim (par _)) (le _)).trans (by simpa using lt.le)
  | insert i s ni ih =>
    obtain ⟨c₁, l₁, l₂⟩ := exists_between lt
    have ne {k} (m : k ∈ s) : k ≠ i := by grind
    have ih := ih (X := fun a j => Lin.Sub.pi (fun b => X (update a i (some b)) j) ⊓ ker (checks n ⌊(1 - κ i) * n⌋₊ (i ∈ p ·)))
      (Y := fun a => Lin.Sub.pi (fun b => Y (update a i (some b))) ⊓ ker (checks n ⌊(1 - κ i) * n⌋₊ (i ∈ p ·))) (p := fun a => (p a.2).erase i)
      (c := n * c + δ * n * Nat.card ι) (c' := n * c₁) (fun a => M.inf (M.pi fun _ => par _) (M.comap _ M.bot)) (fun a k m b d => by
        have o (y) := off (update a i (some y)) k (mem_insert_of_mem m) b (by rwa [update_of_ne (ne m)])
        exact ⟨Class.inf _ (Class.pi _ fun y => (o y).1) (by in_class), fun j => Class.inf _ (Class.pi _ fun y => (o y).2 j) (by in_class)⟩)
      (fun a k m b d => by
        have o (y) := sym (update a i (some y)) k (mem_insert_of_mem m) b (by rwa [update_of_ne (ne m)])
        simp [o, update_comm (ne m)]) (fun a => subset_insert_iff.1 (sub _)) (fun a => by
        filter_upwards [eventually_all.2 fun b => le (update a i (some b))] with j le
        have k := code_le (B := univ.inf (N' j)) (J := fun b => X (update a i (some b)) j ⊓ cond (fun i => x' j (z i (a i))) fun a => (p a).erase i)
          (G := fun b => x' j (z i (some b))) (i ∈ p ·) (lo i) (hi i) δ₀ big (fun b => On (U' j (z i (some b)))ᶜ)
          (fun b _ => (h' j).rk_section (sec j i _).1 (sec j i _).2.1 (sec j i _).2.2) fun b d n => Class.inf _ ((off _ i (by simp) _ (by simpa)).2 j)
            (cond_mem _ fun _ k m => On.compl (sec j k _).2.1 ((h' j).disjoint fun e => ne_of_mem_erase m (inj e).1.symm))
        rw [pi_inf_cond _ _ _ fun a => (p a).erase i, share]
        grw [div_le_div_of_nonneg_right k (rk_nonneg _), add_div, sum_div, mul_div_assoc, mul_div_assoc, div_self_le_one, mul_one]
        refine add_le_add_left ((sum_le_card_nsmul _ _ c fun b _ => ?_).trans (by simp)) _
        have := le b
        rwa [cond_erase _ p i, ← inf_assoc, update_self, cond_congr (y := fun i => x' j (z i (a i))) fun _ k m => by
          rw [update_of_ne (ne_of_mem_erase m)]] at this)
      (by rw [card_insert_of_notMem ni] at l₁; rw [Nat.card_prod, Nat.card_fin]; push_cast at l₁ ⊢; linear_combination mul_lt_mul_of_pos_left l₁ n₀)
    filter_upwards [ih, eventually_le_code (Y := fun b => Y (update (fun _ => none) i b)) h h₀ (hi i) (inj.right i) (e i)
      (fun j n b => (e j).1 ▸ h.disjoint fun e => n (inj e).1.symm) (fun b => (off _ i (by simp) _ (by simp)).1)
      (fun b => ⟨g i b, (fix i b).1, (fix i b).2, by rw [sym _ i (by simp) b (by simp), update_idem]⟩) p (mul_pos (sub_pos.2 l₂) pos)] with x a b
    rw [share, div_le_iff₀ pos] at a ⊢
    rw [update_eq_self_iff.2 rfl] at b
    exact le_of_mul_le_mul_left (by linarith) n₀

end SteinbergForms.Scalar
