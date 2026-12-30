import Gln.GaussianModel.MaassForms.AdicConstants.Chart
import Gln.GaussianModel.MaassForms.AdicConstants.Conditions

noncomputable section
namespace Maass.Adic
open Filter Topology Matrix GaussianFoundations Set Module
open Fintype (card)

variable {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] {ι : σ → Type} [∀ i, Fintype (ι i)]
  {Y Z : ∀ i, Submodule E (ι i → E)} {k : Lin} [Tensor k] (𝒜 : Adic σ E k) (R : Chart ι) {a b p : ∀ i, Matrix (ι i) (ι i) E} {x : Unit → k.M}

theorem image_of_indep {f : k.Map Unit Unit} {X : k.Sub Unit} (h : Indep f.graph X) : f.image X = f.range ⊓ X := by
  refine le_antisymm (le_inf (f.image_mono le_top) (Lin.Map.image_le_iff.2 fun x m => ?_)) fun y m => ?_
  · obtain ⟨z, n, rfl⟩ := (map_inf_pow h .fst).ge (x := x) (by simpa using m)
    have := Lin.Map.mem_graph.1 n.1
    simpa [this] using Lin.Sub.mem_pow.1 n.2 (.inr ())
  obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 m.1
  obtain ⟨z, m, e⟩ := (map_inf_pow h .snd).ge (x := f x) ⟨⟨Sum.elim x (f x), Lin.Map.mem_graph.2 rfl, by simp⟩, Lin.Sub.mem_pow.2 fun _ => m.2⟩
  exact Lin.Map.mem_image.2 ⟨_, Lin.Sub.mem_pow.1 m.2 (.inl ()), (Lin.Map.mem_graph.1 m.1).trans (by simpa using e)⟩

theorem op_eq (h : Bounded a) : 𝒜.op R a = 𝒜.act (R.kernel a) := by simp [op, h]

theorem op_eq_zero (h : ¬Bounded a) : 𝒜.op R a = 0 := by simp [op, h]

theorem op_congr (e : ∀ᶠ i in σ.𝒰, a i = b i) : 𝒜.op R a = 𝒜.op R b := by
  by_cases h : Bounded a
  · rw [op_eq _ _ h, op_eq _ _ (h.congr e), 𝒜.act_congr R h (h.congr e) e]
  · rw [op_eq_zero _ _ h, op_eq_zero _ _ fun k => h (k.congr (e.mono fun _ => .symm))]

theorem op_null (h : Null fun i (p : ι i × ι i) => a i p.1 p.2) : 𝒜.op R a = 0 := (op_eq _ _ (bounded_iff.2 h.moderate)).trans (𝒜.act_null R h)

@[simp] theorem op_zero : 𝒜.op R (fun _ => 0) = 0 := op_null _ _ Null.zero

theorem op_add (h : Bounded a) (h' : Bounded b) : (𝒜.op R fun i => a i + b i) = 𝒜.op R a + 𝒜.op R b := by
  rw [op_eq _ _ h, op_eq _ _ h', op_eq _ _ (h.add h'), 𝒜.act_add R h h']

theorem op_sub (h : Bounded a) (h' : Bounded b) : (𝒜.op R fun i => a i - b i) = 𝒜.op R a - 𝒜.op R b := by
  simp [eq_sub_iff_add_eq, ← op_add _ _ (h.sub h') h']

theorem op_mul (h : Bounded a) (h' : Bounded b) : (𝒜.op R fun i => a i * b i) = 𝒜.op R a * 𝒜.op R b := by
  rw [op_eq _ _ h, op_eq _ _ h', op_eq _ _ (h.mul h'), 𝒜.act_mul R h h']

theorem op_op (h : Bounded a) (h' : Bounded b) (x) : 𝒜.op R a (𝒜.op R b x) = 𝒜.op R (fun i => a i * b i) x := by rw [op_mul _ _ h h']; rfl

theorem top_eq [∀ i, DecidableEq (ι i)] : 𝒜.top R = (𝒜.op R fun _ => 1).range := by unfold top; congr!

theorem op_one [∀ i, DecidableEq (ι i)] (h : x ∈ 𝒜.top R) : 𝒜.op R (fun _ => 1) x = x := by
  obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 (top_eq 𝒜 R ▸ h); simp [op_op]

theorem op_mem_top (a x) : 𝒜.op R a x ∈ 𝒜.top R := by
  classical
  by_cases h : Bounded a
  exacts [Lin.Map.mem_image.2 ⟨𝒜.op R a x, trivial, by simp [op_op, h]⟩, by simp [op_eq_zero _ _ h]]

@[simp] theorem image_top (a) : (𝒜.op R a).image (𝒜.top R) = (𝒜.op R a).range := by
  classical
  by_cases h : Bounded a
  · rw [top, ← Lin.Map.image_comp, ← Lin.Map.mul_eq_comp, ← op_mul _ _ h .one]; simp only [mul_one]
  · simp [op_eq_zero _ _ h]

theorem on_op (a) : (On R.sites).HasMap (𝒜.op R a) := by
  by_cases h : Bounded a; exacts [op_eq 𝒜 R h ▸ 𝒜.on_act R h, op_eq_zero 𝒜 R h ▸ .zero]

theorem perm_op (g a) : (perm g).onMap (𝒜.op R a) = 𝒜.op (R.move g) a := by
  by_cases h : Bounded a
  · rw [op_eq _ _ h, op_eq _ _ h]; exact Lin.Map.graph_injective (by simpa using 𝒜.perm_act R g h)
  · simp [op_eq_zero _ _ h]

theorem op_mem (a) {X : k.Sub Unit} (h : On (↑R.sites)ᶜ X) (m : x ∈ X) : 𝒜.op R a x ∈ X :=
  ((image_of_indep (On.indep_compl (on_op 𝒜 R a) h)).le (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)).2

theorem on_top : On R.sites (𝒜.top R) := (on_op 𝒜 R _).image (Class.top _)

theorem on_sub (Y) : On R.sites (𝒜.sub R Y) := (on_op 𝒜 R _).image (Class.top _)

theorem perm_top (g) : perm g (𝒜.top R) = 𝒜.top (R.move g) := by simp [top, perm_op]

theorem perm_sub (g Y) : perm g (𝒜.sub R Y) = 𝒜.sub (R.move g) Y := by simp [sub, perm_op]

theorem range_le_top (a) : (𝒜.op R a).range ≤ 𝒜.top R := Lin.Map.image_le_iff.2 fun _ _ => Lin.Map.mem_preimage.2 (op_mem_top ..)

theorem sub_le_top (Y) : 𝒜.sub R Y ≤ 𝒜.top R := range_le_top ..

theorem range_mul (h : Bounded a) (h' : Bounded b) : (𝒜.op R fun i => a i * b i).range = (𝒜.op R a).image (𝒜.op R b).range := by
  rw [op_mul _ _ h h']; exact Lin.Map.image_comp ..

theorem range_mul_le (h : Bounded a) (h' : Bounded b) : (𝒜.op R fun i => a i * b i).range ≤ (𝒜.op R a).range :=
  (range_mul _ _ h h').trans_le (Lin.Map.image_mono _ le_top)

theorem rk_mul_le (h : Bounded a) (h' : Bounded b) : rk (𝒜.op R fun i => a i * b i).range ≤ rk (𝒜.op R b).range :=
  range_mul 𝒜 R h h' ▸ Lin.Map.rk_image_le ..

theorem tendsto_top : Tendsto (fun i => rk (𝒜.top R) * (card (ι i) / card (ι i))) σ.𝒰 (𝓝 (rk (𝒜.top R))) := by
  obtain h | h := σ.𝒰.em fun i => card (ι i) = 0
  · rw [top, op_congr (b := fun _ => 0) _ _ (h.mono fun i h => ext (Fintype.card_eq_zero_iff.1 h).elim)]; simp
  · exact tendsto_nhds_of_eventually_eq (h.mono fun i h => by simp [h])

section
variable [∀ i, DecidableEq (ι i)] {s t : ∀ i, Finset (ι i)}

@[simp] theorem bounded_coords (s : ∀ i, Finset (ι i)) : Bounded fun i => coords E (s i) :=
  .of_le_one fun _ _ _ => by rw [coords, diagonal_apply]; split_ifs <;> simp

theorem coords_mul {n : Type} [Fintype n] [DecidableEq n] (s t : Finset n) : coords E s * coords E t = coords E (s ∩ t) := by
  simp only [coords, diagonal_mul_diagonal]; congr; grind

private theorem rk_union (d : ∀ i, Disjoint (s i) (t i)) :
    rk (𝒜.op R fun i => coords E (s i ∪ t i)).range = rk (𝒜.op R fun i => coords E (s i)).range + rk (𝒜.op R fun i => coords E (t i)).range := by
  have sum : (𝒜.op R fun i => coords E (s i ∪ t i)) = (𝒜.op R fun i => coords E (s i)) + 𝒜.op R fun i => coords E (t i) := by
    rw [← op_add _ _ (by simp) (by simp)]; congr; ext1 i; have := Finset.disjoint_left.1 (d i); simp only [coords, diagonal_add]; congr; grind
  rw [← rk_sup_add_inf, rk_eq_zero.2 (?_ : _ ⊓ _ = _), add_zero]
  · refine congrArg _ (le_antisymm (sum ▸ Lin.Map.image_add_le ..) (sup_le ?_ ?_))
    · simpa [coords_mul] using range_mul_le 𝒜 R (bounded_coords fun i => s i ∪ t i) (bounded_coords s)
    · simpa [coords_mul] using range_mul_le 𝒜 R (bounded_coords fun i => s i ∪ t i) (bounded_coords t)
  refine le_bot_iff.1 fun x m => ?_
  obtain ⟨⟨y, -, rfl⟩, z, -, e⟩ := m.imp Lin.Map.mem_image.1 Lin.Map.mem_image.1
  have z i : coords E (s i ∩ t i) = 0 := by simp [coords, Finset.disjoint_iff_inter_eq_empty.1 (d i)]
  simpa [op_op, coords_mul, z] using congrArg (𝒜.op R fun i => coords E (s i)) e.symm

private theorem rk_le_of_card (e : ∀ᶠ i in σ.𝒰, (s i).card = (t i).card) :
    rk (𝒜.op R fun i => coords E (s i)).range ≤ rk (𝒜.op R fun i => coords E (t i)).range := by
  obtain ⟨g, e⟩ := skolem.1 (e.mono fun i => Equiv.Perm.exists_map_finset_eq _ _)
  have b := (Bounded.one (E := E) (α := ι)).submatrix (fun i => g i) fun _ => Equiv.refl _
  have c := (Bounded.one (E := E) (α := ι)).submatrix (fun _ => Equiv.refl _) fun i => g i
  grw [← range_mul_le 𝒜 R (bounded_coords t) c, ← rk_mul_le 𝒜 R b ((bounded_coords t).mul c)]
  refine (congrArg (fun f : k.Map Unit Unit => rk f.range) (op_congr _ _ (e.mono fun i e => ?_))).le
  rw [mul_submatrix_one, one_submatrix_mul]; simp [coords, ← e, Function.comp_def]

theorem tendsto_coords (s : ∀ i, Finset (ι i)) :
    Tendsto (fun i => rk (𝒜.top R) * ((s i).card / card (ι i))) σ.𝒰 (𝓝 (rk (𝒜.op R fun i => coords E (s i)).range)) := by
  have (s : ∀ i, Finset (ι i)) : ∃ c, Tendsto (fun i => rk (𝒜.top R) * ((s i).card / card (ι i))) σ.𝒰 (𝓝 c) :=
    ⟨_, (tendsto_ratio fun i => (s i).card_le_univ).const_mul _⟩
  choose d h using this
  let G s := |d s - rk (𝒜.op R fun i => coords E (s i)).range|
  have compl (s : ∀ i, Finset (ι i)) : G (fun i => (s i)ᶜ) = G s := by
    have a : d s + d (fun i => (s i)ᶜ) = _ := tendsto_nhds_unique ((h _).add (h _)) (by simpa [← mul_add, ← add_div, ← Nat.cast_add] using tendsto_top 𝒜 R)
    have b := rk_union 𝒜 R fun i => disjoint_compl_right (a := s i)
    rw [show (fun i => coords E (s i ∪ (s i)ᶜ)) = fun _ => 1 by simp [coords], ← top_eq] at b
    exact abs_eq_abs.2 (.inr (by linarith))
  have double s : ∃ t, G t = 2 * G s := by
    wlog l : ∀ᶠ i in σ.𝒰, (s i).card ≤ (s i)ᶜ.card generalizing s
    · exact compl s ▸ this _ ((σ.𝒰.eventually_not.2 l).mono fun i l => by simpa using (not_le.1 l).le)
    choose t sub e using fun i => Finset.exists_subset_card_eq (min_le_right (s i).card (s i)ᶜ.card)
    replace e := l.mono fun i l => (e i).trans (min_eq_left l)
    have disj i : Disjoint (s i) (t i) := le_compl_iff_disjoint_left.1 (sub i)
    have a : d (fun i => s i ∪ t i) = 2 * d s := tendsto_nhds_unique_of_eventuallyEq (h _) ((h s).const_mul 2)
      (e.mono fun i e => by simp only [Finset.card_union_of_disjoint (disj i), e, Nat.cast_add]; ring)
    refine ⟨fun i => s i ∪ t i, ?_⟩
    simp only [G, a, rk_union 𝒜 R disj, (rk_le_of_card 𝒜 R e).antisymm (rk_le_of_card 𝒜 R (e.mono fun _ => .symm)), ← two_mul, ← mul_sub, abs_mul, abs_two]
  have small (n : ℕ) : ∀ s, G s ≤ 2⁻¹ ^ n := by
    induction n with
    | zero => exact fun s => abs_sub_le_of_nonneg_of_le (ge_of_tendsto' (h s) fun _ => mul_nonneg (rk_nonneg _) (by positivity)) (le_of_tendsto' (h s) fun i =>
        (mul_le_of_le_one_left (by positivity) (rk_le_one _)).trans (div_le_one_of_le₀ (Nat.cast_le.2 (s i).card_le_univ) (by simp))) (rk_nonneg _) (rk_le_one _)
    | succ n k => intro s; obtain ⟨t, e⟩ := double s; rw [pow_succ]; linarith [k t]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) (by norm_num)) (small · s))) ▸ h s

end

theorem exists_isProj (Y : ∀ i, Submodule E (ι i → E)) : ∃ p : ∀ i, Matrix (ι i) (ι i) E, ∀ i, IsProj (Y i) (p i) := by
  classical choose _ p h _ using fun i => exists_pivots (Y i); exact ⟨p, h⟩

theorem bounded_proj (h : ∀ i, IsProj (Y i) (p i)) : Bounded p := .of_le_one fun i => (h i).norm_le

private theorem range_proj_le (h : ∀ i, IsProj (Y i) (a i)) (h' : ∀ i, IsProj (Z i) (b i)) (l : ∀ᶠ i in σ.𝒰, Y i ≤ Z i) :
    (𝒜.op R a).range ≤ (𝒜.op R b).range :=
  op_congr 𝒜 R (l.mono fun i => (h' i).mul_eq (h i)) ▸ range_mul_le 𝒜 R (bounded_proj h') (bounded_proj h)

theorem sub_eq (h : ∀ i, IsProj (Y i) (p i)) : 𝒜.sub R Y = (𝒜.op R p).range :=
  have k i := Classical.epsilon_spec ⟨_, h i⟩
  (range_proj_le _ _ k h (by simp)).antisymm (range_proj_le _ _ h k (by simp))

theorem sub_mono (h : ∀ᶠ i in σ.𝒰, Y i ≤ Z i) : 𝒜.sub R Y ≤ 𝒜.sub R Z := by
  obtain ⟨⟨_, p⟩, _, q⟩ := And.intro (exists_isProj Y) (exists_isProj Z)
  rw [sub_eq _ _ p, sub_eq _ _ q]; exact range_proj_le _ _ p q h

theorem tendsto_sub (Y : ∀ i, Submodule E (ι i → E)) :
    Tendsto (fun i => rk (𝒜.top R) * (finrank E (Y i) / card (ι i))) σ.𝒰 (𝓝 (rk (𝒜.sub R Y))) := by
  classical
  choose s p h c e e' using fun i => exists_pivots (Y i)
  have a := rk_mul_le 𝒜 R (bounded_proj h) (bounded_coords s)
  have b := rk_mul_le 𝒜 R (bounded_coords s) (bounded_proj h)
  simp only [e, e'] at a b
  simpa only [sub_eq _ _ h, a.antisymm b, c] using tendsto_coords 𝒜 R s

theorem rk_sub (Y : ∀ i, Submodule E (ι i → E)) : rk (𝒜.sub R Y) = rk (𝒜.top R) * dim Y :=
  tendsto_nhds_unique (tendsto_sub 𝒜 R Y) ((tendsto_dim Y).const_mul _)

end Maass.Adic
