import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SubspaceReduction

noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix FormsAsCovers.Tuples Folding

theorem saturated_img {K α β : Type} [OpField K] [Fintype α] [Fintype β] (x : Matrix α β K) : Saturated (Mx.img x) :=
  sup_bot_eq (Mx.img x) ▸ (saturated_bot_pi (A := K) (ι := α)).sup_of_field (Submodule.fg_range (Mx.lin x))

theorem exists_inverse {K α β : Type} [OpField K] [Fintype α] [Fintype β] (x : Matrix α β K) : ∃ y : Matrix β α K, x * y * x = x := by
  classical
  obtain ⟨p, i, e⟩ := Mx.saturated_iff_img.1 (saturated_img x)
  choose y k using fun a => Mx.mem_img.1 (e.ge (Mx.mem_img.2 ⟨Pi.single a 1, rfl⟩))
  refine ⟨(of y)ᵀ, ?_⟩
  rw [show x * (of y)ᵀ = p from Matrix.ext fun r a => by simpa using! congrFun (k a) r]
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  obtain ⟨w, k⟩ := Mx.mem_img.1 (e.le (Mx.mem_img.2 ⟨v, rfl⟩))
  rw [← mulVec_mulVec, ← k, mulVec_mulVec, i]

variable {B : Ground} {P ρ : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ρ] [DecidableEq ρ] {deg : ρ → Deg H}
  (R : Inner Y H A) {S : Set Site} {a b : Deg H}

local notation "Ω" => UltraPower (Ground.E B) tripleUltrafilter

def farValue : UltraPower Y.K late →+* Ω := A.ι.toRingHom.comp (value R)

theorem commute_farValue {T c} {x : Ω} (l : Lies (B.rows ∪ R.site '' T) x) (o : Lies Tᶜ c) : Commute x (R.farValue c) := Apart.commute ⟨_, l, A.ι.lies_iff.2 (lies_value o)⟩

set_option maxHeartbeats 800000 in
theorem exists_greatest (Λ : blocks Y deg →+ Ω) (c : S.Countable) (null : ∀ s : blocks Y deg, (∀ i j, Y.seq (s.1 i j) = 0) → Λ s = 0)
    (on : ∀ {T s}, S ⊆ Tᶜ → s ∈ fresh Y deg T → Lies (B.rows ∪ R.site '' Tᶜ) (Λ s)) (const : ∀ {c} s, Lies Sᶜ c → Λ (scalar deg c * s) = R.farValue c * Λ s) :
    ∃ a ∈ fresh Y deg S, ∀ {n} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (fresh Y deg S)), Mx.rk (M.map (Λ ·)) ≤ (n + 1) * ‖Λ a‖ := by
  classical
  have count := c
  have key {n T} (E : Fin (n + 1) → Fin (n + 1) → UltraPower Y.K late) (u : Hall.IsUnits E) (o : ∀ i j, Lies T (E i j)) (sub : S ⊆ Tᶜ) (M : Matrix _ _ (blocks Y deg))
      (m : ∀ i j, M i j ∈ fresh Y deg T) : Mx.rk (M.map (Λ ·)) = (n + 1) * ‖Λ (∑ i, ∑ j, scalar deg (E i j) * M i j)‖ := by
    rw [rk_fold (u.map R.farValue) (M.map (Λ ·)) fun a b i j => (R.commute_farValue (on sub (m i j)) (by simpa using o a b)).symm]
    simp [const _ ((o _ _).mono (Set.subset_compl_comm.1 sub))]
  have units {V : Set Site} (c : V.Countable) : ∃ (T : ℕ → Set Site) (E : ∀ n, Fin (n + 1) → Fin (n + 1) → UltraPower Y.K late), (Pairwise fun a b => T a ⊆ (T b)ᶜ) ∧
      ∀ n, Hall.IsUnits (E n) ∧ (∀ i j, Lies (T n) (E n i j)) ∧ V ⊆ (T n)ᶜ := by
    obtain ⟨⟨J, d⟩, ⟨e⟩⟩ := And.intro (Yoneda.exists_avoid c) (Cardinal.eq (α := ℕ × Site) (β := Site) |>.1 (by simp))
    choose E _ u _ using fun n => Hall.exists_units (Fin (n + 1)) (UltraPower Y.K late) c
    let K (n) := ((Function.Embedding.sectR n _).trans e.toEmbedding).trans J
    exact ⟨fun n => K n '' .univ, _, by rintro a b n _ ⟨s, -, rfl⟩ ⟨t, -, e⟩; simp [K, n.symm] at e,
      fun n => ⟨(u n).map (moveHom (K n)), fun _ _ => lies_move _ (Nominal.lies _), fun t m ⟨_, _, e⟩ => d.notMem_of_mem_right m ⟨_, e⟩⟩⟩
  let f (s : fresh Y deg S) := ‖Λ s‖
  have bdd : BddAbove (.range f) := ⟨1, Set.forall_mem_range.2 fun _ => Laurent.rank_le_one _⟩
  have : Nonempty (fresh Y deg S) := ⟨⟨0, zero_mem _⟩⟩
  choose s large using fun n : ℕ => exists_lt_of_lt_ciSup (f := f) (sub_lt_self _ (Nat.one_div_pos_of_nat (n := n)))
  obtain ⟨V, few, lies⟩ := exists_lies fun n i j => (s n).1.1 i j
  obtain ⟨T, E, apart, h⟩ := units (count.union (c.union few))
  simp only [Set.union_subset_iff] at h
  let t (n) : blocks Y deg := ⟨.of fun i j k => if n ≤ k.1 then (s n).1.1 i j k else 0, fun i j k => by rw [of_apply]; split; exacts [(s n).1.2 i j k, zero_mem _]⟩
  have mem {Z n} (o : (s n).1 ∈ fresh Y deg Z) : t n ∈ fresh Y deg Z := Lies.of o fun g e => Matrix.ext fun i j => funext fun k =>
    (smul_ite_zero (n ≤ k.1) g ((s n).1.1 i j k)).trans (congrArg (ite (n ≤ k.1) · 0) (congrFun₃ e i j k))
  have same (n) : Λ (t n) = Λ (s n) := sub_eq_zero.1 <| (map_sub Λ ..).symm.trans <| null _ fun _ _ =>
    Yoneda.null_iff.2 fun ε p => ((tendsto_stage.mono_right Nat.hyperfilter_le_atTop).eventually_ge_atTop n).mono fun k l => by simpa [t, l] using p.le
  let M (n) : Matrix (Fin (n + 1)) (Fin (n + 1)) (blocks Y deg) := .of fun i j => if i.1 = j + 1 then t n else 0
  have low {Z n} (o : (s n).1 ∈ fresh Y deg Z) (i j) : M n i j ∈ fresh Y deg Z := by simp only [M, of_apply]; split; exacts [mem o, zero_mem _]
  let w (n) := ∑ i, ∑ j, scalar deg (E n i j) * M n i j
  let sum (N : ℕ → Finset ℕ) : blocks Y deg := ⟨.of fun i j k => ∑ n ∈ N k.1, (w n).1 i j k, fun i j k => sum_mem fun n _ => (w n).2 i j k⟩
  have off {Z N} (o : ∀ k, ∀ n ∈ N k, (s n).1 ∈ fresh Y deg Z ∧ T n ⊆ Zᶜ) : sum N ∈ fresh Y deg Z := lies_pi.2 fun i => lies_pi.2 fun j => lies_pi.2 fun k =>
    Finset.sum_induction _ (Lies Zᶜ) (fun _ _ a b => (lies_prod.2 ⟨a, b⟩).of (by simp +contextual)) (.of_fixed smul_zero) fun n m =>
      ((Lies.apply (show w n ∈ fresh Y deg Z from sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (scalar_mem (((h n).2.1 _ _).mono (o _ n m).2)) (low (o _ n m).1 _ _)) i).apply j).apply k
  have split (n) : sum .Iic = w n + sum (Finset.Iic · |>.erase n) := Subtype.ext <| Matrix.ext fun i j => funext fun k => by
    by_cases l : n ≤ k.1
    · exact (Finset.add_sum_erase _ (fun n => (w n).1 i j k) (Finset.mem_Iic.2 l)).symm
    have z (a b i) : (M n a b).1 i j k = 0 := by simp only [M, of_apply]; split <;> simp [t, l]
    simp [sum, l, w, Matrix.sum_apply, mul_apply, z]
  have top : ⨆ s, f s ≤ ‖Λ (sum .Iic)‖ := by
    refine le_of_tendsto' (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2).const_sub (⨆ s, f s)) fun n : ℕ => (?_ : _ - 2 * (n + 1 : ℝ)⁻¹ ≤ _)
    have far (m) : (s m).1 ∈ fresh Y deg (T n) := (lies.apply m).mono (h n).2.2.2.2
    have rest := off (Z := T n) (N := (Finset.Iic · |>.erase n)) fun _ m k => ⟨far m, apart (Finset.ne_of_mem_erase k)⟩
    rw [split n]; generalize sum (Finset.Iic · |>.erase n) = r at rest
    specialize key (E n) (h n).1 (h n).2.1 (h n).2.2.1 (M n + diagonal fun _ => r) fun i j => add_mem (low (far n) i j) (by rw [diagonal_apply]; split; exacts [rest, zero_mem _])
    have one : Λ ((∑ i, scalar deg (E n i i)) * r) = Λ r := by
      simp only [Finset.sum_mul, map_sum, const _ (((h n).2.1 _ _).mono (Set.subset_compl_comm.1 (h n).2.2.1))]
      rw [← Finset.sum_mul, ← map_sum, (h n).1.sum, map_one, one_mul]
    conv_rhs at key => simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul]
    rw [Λ.map_add, one, ← Λ.map_add] at key
    replace key := (rk_subdiagonal (a := Λ (s n)) _ fun i j l => by
      rw [map_apply, Matrix.add_apply, diagonal_apply_ne _ l.ne', add_zero]; simp only [M, of_apply]; split; exacts [by rw [same], Λ.map_zero]).trans key.le
    have := Laurent.rank_le_one (Λ (s n))
    specialize large n
    simp only [f, w] at large ⊢; field_simp at large ⊢; linarith
  refine ⟨_, off (N := .Iic) fun _ n _ => ⟨(s n).2, Set.subset_compl_comm.1 (h n).2.2.2.1⟩, fun {n} M => ?_⟩
  obtain ⟨V, few, lies⟩ := exists_lies fun a b i j => (M a b).1.1 i j
  obtain ⟨T, E, -, h⟩ := units (count.union (c.union few))
  simp only [Set.union_subset_iff] at h
  exact (key (E n) (h n).1 (h n).2.1 (h n).2.2.1 (M.map (↑)) fun i j => ((lies.apply i).apply j).mono (h n).2.2.2.2).trans_le (mul_le_mul_of_nonneg_left ((le_ciSup bdd
    ⟨∑ i, ∑ j, scalar deg (E n i j) * M i j,
      sum_mem fun i _ => sum_mem fun j _ => mul_mem (scalar_mem (((h n).2.1 i j).mono (Set.subset_compl_comm.1 (h n).2.2.2.1))) (M i j).2⟩).trans top) (by positivity))

theorem act_lies {s} (j : Joins a b s) (l : Lies S s) (x y) : Lies (B.rows ∪ R.site '' S) (A.ι (R.act a b s x y)) := by
  obtain ⟨T, sub, k, l⟩ := l
  refine A.ι.lies_iff.2 ⟨B.rows ∪ R.site '' T, by gcongr, (B.countable.mono Set.subset_union_left).union (k.image _), fun g' f => ?_⟩
  obtain ⟨g, e⟩ := R.exists_perm fun t m => f t (.inl m)
  have := R.smul j (fun t m => f t (.inl m)) e
  rw [l g fun t m => R.site.injective ((e t).symm.trans (f _ (.inr ⟨t, m, rfl⟩)))] at this
  exact (congrFun₂ this x y).symm

set_option maxHeartbeats 800000 in
theorem exists_generic (ca : IsConvex a.1) (cb : IsConvex b.1) [Nonempty ρ] (p : Matrix (Fin (R.n a)) ρ Ω) (q : Matrix ρ (Fin (R.n b)) Ω) {V : Set Site} (few : V.Countable) :
    letI f (s) := q * (R.act a b s).map A.ι * p
    ∃ (S : Set Site) (s : _), S.Countable ∧ Joins a b s ∧ Lies Vᶜ s ∧ ∀ t, Joins a b t → Lies Sᶜ t → ∀ x y : Matrix ρ ρ Ω, f s * x = 0 → y * f s = 0 → y * f t * x = 0 := by
  obtain ⟨U, count, on⟩ := exists_lies (fun i j => p i j, fun i j => q i j)
  have rows := B.countable.mono Set.subset_union_left
  obtain ⟨E, T, u, small, off, here⟩ := Hall.exists_units ρ Ω (rows.union count)
  replace here : Lies T E := lies_pi.2 fun i => lies_pi.2 (here i); replace off := off.subset_compl_left
  obtain ⟨S, c, sub, more⟩ : ∃ S : Set Site, S.Countable ∧ U ∪ T ⊆ B.rows ∪ R.site '' S ∧ V ⊆ S := ⟨_, ((count.union small).preimage R.site.injective).union few,
    fun t m => or_iff_not_imp_left.2 fun n => let ⟨i, e⟩ := R.range_site.ge n; ⟨i, .inl (show R.site i ∈ U ∪ T from e ▸ m), e⟩, Set.subset_union_right⟩
  let f (s) := q * (R.act a b s).map A.ι * p
  let μ : Matrix ρ ρ Ω →+ Ω := .mk' (fun x => ∑ i, ∑ j, E i j * x i j) fun _ _ => by simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  have entry {Z T s} (j : Joins a b s) (l : Lies T s) (k : B.rows ∪ R.site '' T ∪ U ⊆ Z) (x y) : f s x y ∈ lying Ω Z :=
    have on := lies_prod.1 (on.mono (Set.subset_union_right.trans k))
    (lying Ω Z).sum_mem (t := .univ) fun i _ => mul_mem ((lying Ω Z).sum_mem (t := .univ) fun n _ => mul_mem ((on.2.apply x).apply n) ((R.act_lies j l n i).mono (Set.subset_union_left.trans k))) ((on.1.apply i).apply y)
  have joins (s : blocks Y ![a, b]) : Joins a b (s.1 1 0) := ⟨ca, cb, s.2 1 0⟩
  obtain ⟨s, m, max⟩ := R.exists_greatest (deg := ![a, b]) (μ.comp (.mk' (f <| ·.1 1 0) fun s t => by
    simp only [f, Subring.coe_add, Matrix.add_apply, R.add (joins s) (joins t), Matrix.map_add _ (map_add A.ι), Matrix.mul_add, Matrix.add_mul])) c
    (fun s z => by simp [f, R.null (joins s) (z 1 0)])
    (fun {Z s} l m => have k := sub.trans (Set.union_subset_union_right _ (Set.image_mono l))
      (lying Ω _).sum_mem fun i _ => sum_mem fun j _ => mul_mem (((here.apply i).apply j).mono (Set.subset_union_right.trans k))
        (entry (joins s) ((Lies.apply m 1).apply 0) (Set.union_subset le_rfl (Set.subset_union_left.trans k)) i j))
    fun {z} s o => by
      have x (i j) := R.commute_farValue (((here.apply i).apply j).mono (Set.subset_union_right.trans sub)) o
      have y (i j) := R.commute_farValue ((((lies_prod.1 on).2.apply i).apply j).mono (Set.subset_union_left.trans sub)) o
      have e : R.act a b ((scalar ![a, b] z * s).1 1 0) = value R z • R.act a b (s.1 1 0) := by
        rw [show (scalar ![a, b] z * s).1 1 0 = (fun _ => Y.const fun _ => z) * s.1 1 0 from diagonal_mul .., ← R.mul (joins s) ⟨cb, cb, fun _ => const_mem_sub ..⟩,
          R.const (fun _ _ => z) cb, Matrix.smul_mul, R.mul (t := 1) (joins s) ⟨cb, cb, fun _ => Y.all.one (by simp)⟩, one_mul]; rfl
      change ∑ i, ∑ j, E i j * (q * (R.act a b _).map A.ι * p) i j = _ * ∑ i, ∑ j, E i j * f _ i j
      simp only [e, f, mul_apply, map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, show A.ι (value R z) = R.farValue z from rfl, Finset.mul_sum, Finset.sum_mul, mul_assoc,
        (x _ _).left_comm, (y _ _).left_comm]
  refine ⟨S, _, c, joins s, ((Lies.apply m 1).apply 0).mono (Set.compl_subset_compl.2 more), fun t j l x y x0 y0 => ?_⟩
  let C := (lying Ω Tᶜ).matrix (n := ρ)
  have mem {s} (j : Joins a b s) (l : Lies Sᶜ s) : f s ∈ C := entry j l <| by
    rintro _ ((m | ⟨i, m, rfl⟩) | m) k
    exacts [off k (.inl m), (sub (.inr k)).elim (off k <| .inl ·) (m <| R.site.injective.mem_set_image.1 ·), off k (.inr m)]
  have comm {x} (m : x ∈ C) (a b i j) : Commute (E a b) (x i j) := Apart.commute ⟨_, (here.apply a).apply b, m i j⟩
  have mul {x} (m : x ∈ C) (y) : μ (x * y) = μ x * μ y := by
    have e (i j a b) : E i j * x i j * (E a b * y a b) = E i j * E a b * (x i j * y a b) := (comm m a b i j).symm.mul_mul_mul_comm ..
    simp only [μ, AddMonoidHom.mk'_apply, Finset.sum_mul]
    simp only [mul_apply, Finset.mul_sum, e, u.mul, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have own := mem (joins s) ((Lies.apply m 1).apply 0)
  obtain ⟨w, k, e⟩ : ∃ w ∈ C, f (s.1 1 0) * w * f (s.1 1 0) = f (s.1 1 0) := by
    generalize f (s.1 1 0) = x at own
    obtain ⟨⟨w, e⟩, Z, le, c, l⟩ := And.intro (exists_inverse x) (lies_pi.2 fun i => lies_pi.2 (own i) : Lies Tᶜ fun i j => x i j)
    obtain ⟨g, fix, k⟩ := exists_within (fun i j => w i j) c le (by rw [Set.sdiff_eq, ← Set.compl_union]; exact (Yoneda.exists_avoid (small.union c)).elim fun J k => (Set.infinite_range_of_injective J.injective).mono k.subset_compl_right)
    have same (i j) : g • x i j = x i j := congrFun₂ (l g fix) i j
    exact ⟨w.map (g • ·), fun i j => (k.apply i).apply j, Matrix.ext fun i j => by simpa [mul_apply, Finset.smul_sum, same] using congrArg (g • ·) (congrFun₂ e i j)⟩
  have fresh : blocks.single (deg := ![a, b]) 1 0 t j.3 ∈ fresh Y _ S := l.of fun g e => Matrix.ext fun i j => (smul_ite_zero ..).trans (congrArg (ite _ · 0) e)
  obtain ⟨z, dvd⟩ := Yoneda.dvd_of_rk (a := μ (f (s.1 1 0))) (b := μ (f t)) (x := μ (1 - w * f (s.1 1 0))) (by
    convert max (n := 1) !![⟨s, m⟩, ⟨_, fresh⟩; 0, ⟨s, m⟩] using 2
    exacts [by ext1 i j; fin_cases i <;> fin_cases j; exacts [rfl, rfl, by simp [f, R.act_zero ca cb], rfl], by norm_num, rfl]) (by
      rw [← mul own, mul_one_sub, ← mul_assoc, e, sub_self, map_zero])
  have left := sub_mem (one_mem C) (mul_mem own k)
  have zero := rk_fold u _ (comm (mul_mem left (mul_mem (mem j l) (sub_mem (one_mem C) (mul_mem k own)))))
  change _ = _ * ‖μ _‖ at zero
  rw [mul left, mul (mem j l), dvd, ← mul_assoc (μ _), ← mul left, one_sub_mul _ (f (s.1 1 0)), e, sub_self, map_zero, zero_mul, norm_zero, mul_zero, Mx.rk_eq_zero] at zero
  have := congr(y * $zero * x)
  change f _ * x = 0 at x0; change y * f _ = 0 at y0
  rwa [← mul_assoc y, mul_one_sub y, ← mul_assoc y, y0, zero_mul, sub_zero, ← mul_assoc y, mul_assoc _ _ x, one_sub_mul, mul_assoc w, x0, mul_zero, sub_zero, mul_zero, zero_mul] at this

theorem exists_generic' {α β : Type} [Fintype α] [Fintype β] (ca : IsConvex a.1) (cb : IsConvex b.1) (p : Matrix (Fin (R.n a)) α Ω) (q : Matrix β (Fin (R.n b)) Ω) {V : Set Site}
    (few : V.Countable) : letI f (s) := q * (R.act a b s).map A.ι * p
    ∃ (S : Set Site) (s : _), S.Countable ∧ Joins a b s ∧ Lies Vᶜ s ∧ ∀ t, Joins a b t → Lies Sᶜ t → ∀ (x : Matrix α α Ω) (y : Matrix β β Ω), f s * x = 0 → y * f s = 0 → y * f t * x = 0 := by
  classical
  have part {γ : Type} [Fintype γ] (e : γ ↪ Option (α ⊕ β)) : ∃ (i : Matrix γ (Option (α ⊕ β)) Ω) (o : Matrix (Option (α ⊕ β)) γ Ω), i * o = 1 :=
    ⟨.submatrix 1 e id, .submatrix 1 id e, by rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, one_mul, submatrix_one_embedding]⟩
  obtain ⟨⟨i, o, e⟩, i', o', e'⟩ := And.intro (part (.trans .inl .some)) (part (.trans .inr .some))
  obtain ⟨S, s, c, j, l, k⟩ := R.exists_generic ca cb (p * i) (o' * q) few
  have cancel {γ δ : Type} [Fintype γ] {i : Matrix γ (Option (α ⊕ β)) Ω} {o : Matrix (Option (α ⊕ β)) γ Ω} (e : i * o = 1) (x : Matrix γ δ Ω) : i * (o * x) = x := by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
  refine ⟨S, s, c, j, l, fun t j l x y x0 y0 => ?_⟩
  have := congr(i' * $(k t j l (o * x * i) (o' * y * i') (by simpa [Matrix.mul_assoc, cancel e] using congr(o' * $x0 * i)) (by simpa [Matrix.mul_assoc, cancel e'] using congr(o' * $y0 * i))) * o)
  simpa [Matrix.mul_assoc, cancel e, cancel e', e] using this

end FormsAsCovers.Summit.Prime.Inner
