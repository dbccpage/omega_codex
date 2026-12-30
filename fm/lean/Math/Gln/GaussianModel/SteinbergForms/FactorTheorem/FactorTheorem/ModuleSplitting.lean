import Gln.GaussianModel.SteinbergForms.Variety.Frames.Kernels

namespace SteinbergForms.Twin

open GaussianFoundations Maass Filter Topology Set

variable {G : DimGroup} {P P' Q Q' : Cell G} {K K' V : Set G}

def base (P : Cell G) : Set G := {g | ∃ a, (g, a) ∈ P}

theorem isOpen_base (P : Cell G) : IsOpen (base P) := by
  convert isOpenMap_fst _ P.isOpen; ext; simp [base]

@[simp] theorem base_sup : base (P ⊔ Q) = base P ∪ base Q := by ext; simp [base, exists_or]

@[simp] theorem base_inf : base (P ⊓ Q) = base P ∩ base Q := Set.ext fun _ => ⟨fun ⟨a, p, q⟩ => ⟨⟨a, p⟩, a, q⟩, fun ⟨⟨a, p⟩, b, q⟩ =>
  have r : (a ⊓ b).Pos := fun i => lt_min (Cell.pos p i) (Cell.pos q i)
  ⟨_, Cell.mem_of_le p r inf_le_left, Cell.mem_of_le q r inf_le_right⟩⟩

theorem exists_cell {p : Cell G → Prop} (k : IsCompact K) (z : p 0) (s : ∀ P Q, p P → p Q → p (P ⊔ Q)) (h : ∀ g ∈ K, ∃ P, g ∈ base P ∧ p P) :
    ∃ P, K ⊆ base P ∧ p P :=
  k.induction_on (p := fun K => ∃ P, K ⊆ base P ∧ p P) ⟨0, by simp, z⟩ (fun _ _ l ⟨P, a, b⟩ => ⟨P, l.trans a, b⟩)
    (fun _ _ ⟨P, a, b⟩ ⟨Q, c, d⟩ => ⟨_, (union_subset_union a c).trans base_sup.ge, s P Q b d⟩) fun g m =>
      have ⟨P, a, b⟩ := h g m; ⟨_, mem_nhdsWithin_of_mem_nhds ((isOpen_base P).mem_nhds a), P, le_rfl, b⟩

theorem exists_base (k : IsCompact K) : ∃ P, K ⊆ base P := (Cell.exists_le_on k 1).imp fun _ h g m => ⟨1, h g m 1 Width.pos_one le_rfl⟩

theorem eventually_scale_le (s : Q.supp ⊆ base P) : ∀ᶠ t : Width in 𝓝 0, t • Q ≤ P := by
  have : ∀ᶠ t : Width in 𝓝 0, ∀ g ∈ Q.supp, ∃ a, (g, a) ∈ P ∧ ∀ i, t i * Q.peak i < a i :=
    Q.isCompact_supp.eventually_forall_of_forall_eventually fun g m => by
      obtain ⟨a, h⟩ := s m
      refine (Eventually.prod_nhds ((eventually_all (p := fun i (t : Width) => t i * Q.peak i < a i)).2 fun i => ?_)
        ((P.isOpen.preimage (.prodMk_left a)).eventually_mem h)).mono
        fun p (h : (∀ i, p.1 i * Q.peak i < a i) ∧ _) => ⟨a, h.2, h.1⟩
      exact (Continuous.tendsto' (f := fun t : Width => t i * Q.peak i) (by fun_prop) 0 0 (by simp)).eventually_lt_const (Cell.pos h i)
  refine this.mono fun t h => Cell.le_def.2 fun g b m => ?_
  obtain ⟨a, p, l⟩ := h g (Cell.supp_scale_subset _ _ (Cell.mem_supp m))
  exact Cell.mem_of_le p (Cell.pos m) ((Cell.le_peak m).trans (Cell.peak_scale (Cell.mem_scale.1 m).1 Q ▸ fun i => (l i).le))

variable {N : Lin} [Sited N] {I : Type*} (l : Filter I) (L : I → Cell G → N.Sub Unit) (d : N.Sub Unit → N.Sub Unit → ℝ) {e e' : ℝ}

variable (P Q) in
def Apart : Prop := ∀ A B, ∀ᶠ i in l, L i A ⊓ L i B ≤ L i (A ⊔ P) ⊓ L i B ⊔ L i A ⊓ L i (B ⊔ Q)

variable (P e) in
def Good : Prop := ∀ A C, A ≤ C → C ≤ A ⊔ P → ∀ᶠ i in l, d (L i A) (L i C) ≤ e * (rk (L i A) - rk (L i C))

variable {l L d}

theorem Apart.symm (h : Apart P Q l L) : Apart Q P l L := fun A B => (h B A).mono fun _ h => by
  rwa [inf_comm, inf_comm (L _ (A ⊔ Q)), inf_comm (L _ A), sup_comm]

variable (anti : ∀ i, Antitone (L i))

include anti

theorem Apart.mono (h : Apart P Q l L) (p : P' ≤ P) (q : Q' ≤ Q) : Apart P' Q' l L := fun A B => (h A B).mono fun i h =>
  h.trans (sup_le_sup (inf_le_inf_right _ (anti i (sup_le_sup_left p A))) (inf_le_inf_left _ (anti i (sup_le_sup_left q B))))

theorem Apart.sup (h : Apart P Q l L) (k : Apart P' Q l L) : Apart (P ⊔ P') Q l L := fun A B => by
  filter_upwards [h A B, k (A ⊔ P) B] with i h k
  exact h.trans (sup_le (k.trans (sup_le_sup (by rw [sup_assoc]) (inf_le_inf_right _ (anti i le_sup_left)))) le_sup_right)

theorem exists_apart (k : IsCompact K) (k' : IsCompact K') (h : ∀ g ∈ K, ∀ g' ∈ K', ∃ P Q, g ∈ base P ∧ g' ∈ base Q ∧ Apart P Q l L) :
    ∃ P Q, K ⊆ base P ∧ K' ⊆ base Q ∧ Apart P Q l L := by
  have step {K K' : Set G} (k : IsCompact K) (k' : IsCompact K') (h : ∀ g ∈ K, ∃ P Q, {g} ⊆ base P ∧ K' ⊆ base Q ∧ Apart P Q l L) :
      ∃ Q P, K' ⊆ base Q ∧ K ⊆ base P ∧ Apart Q P l L :=
    have ⟨P, p, Q, q, h⟩ := exists_cell (p := fun P => ∃ Q, K' ⊆ base Q ∧ Apart P Q l L) k
      ((exists_base k').imp fun _ h => ⟨h, fun _ _ => by simp⟩)
      (fun _ _ ⟨Q, a, b⟩ ⟨Q', c, d⟩ => ⟨Q ⊓ Q', by simp [a, c], (b.mono anti le_rfl inf_le_left).sup anti (d.mono anti le_rfl inf_le_right)⟩)
      fun g m => have ⟨P, Q, p, h⟩ := h g m; ⟨P, p rfl, Q, h⟩
    ⟨Q, P, q, p, h.symm⟩
  exact step k' k fun g' m' => step k isCompact_singleton fun g m => by simpa using h g m g' m'

theorem Good.mono (h : Good P l L d e) (p : P' ≤ P) (k : e ≤ e') : Good P' l L d e' := fun A C a c =>
  (h A C a (c.trans (sup_le_sup_left p A))).mono fun i h => h.trans (mul_le_mul_of_nonneg_right k (sub_nonneg.2 (rk_mono (anti i a))))

variable (add : ∀ᶠ i in l, ∀ A B B' C, L i A ≤ L i B ⊔ L i B' → d (L i A) (L i C) ≤ d (L i B) (L i C) + d (L i B') (L i C))

include add

theorem good_of_cuts {lo hi : ℕ → Cell G} {n : ℕ} (p : 0 ≤ e) (z : 0 < n) (big : e * (n + 1) ≤ e' * n) (a : ∀ k, Good (lo k) l L d e)
    (b : ∀ k, Good (hi k) l L d e) (s : ∀ k, Apart (lo k) (hi (k + 1)) l L) (c : ∀ k < 2 * n + 1, P ≤ lo k ⊔ hi k) : Good P l L d e' := fun A C ac ca => by
  let f (Q : Cell G) := C ⊓ (A ⊔ Q)
  have low Q : A ≤ f Q := le_inf ac le_sup_left
  have top {Q Q'} (h : P ≤ Q ⊔ Q') : C ≤ f Q ⊔ Q' := by
    rw [sup_inf_right, sup_assoc]; exact le_inf le_sup_left (ca.trans (sup_le_sup_left h A))
  have sum m (h : m ≤ n) : ∀ᶠ i in l, m * d (L i A) (L i C) ≤ e * (m * (rk (L i A) - rk (L i C)) + (rk (L i A) - rk (L i (f (lo (2 * m)))))) := by
    induction m with
    | zero => exact .of_forall fun i => by simpa using mul_nonneg p (sub_nonneg.2 (rk_mono (anti i (low (lo 0)))))
    | succ m ih =>
      have c₁ := top ((c (2 * m + 1) (by omega)).trans (sup_comm ..).le)
      filter_upwards [ih (by omega), add, s (2 * m) A A, s (2 * m + 1) (f (hi (2 * m + 1))) (f (lo (2 * (m + 1)))),
        b _ _ C inf_le_left (top (c (2 * m) (by omega))), a _ _ C inf_le_left c₁] with i ih add s s' b a
      rw [inf_idem] at s
      have x := add A (f _) (f _) C (s.trans (sup_le_sup (inf_le_left.trans (anti i inf_le_right)) (inf_le_right.trans (anti i inf_le_right))))
      have y := rk_mono (s'.trans (sup_le (inf_le_left.trans (anti i c₁)) (inf_le_right.trans (anti i (top (c (2 * (m + 1)) (by omega)))))))
      have z := rk_mono (sup_le (anti i (low (hi (2 * m + 1)))) (anti i (low (lo (2 * (m + 1))))))
      have := mul_le_mul_of_nonneg_left ((rk_sup_add_inf ..).ge.trans (add_le_add z y)) p
      push_cast; linarith
  refine (sum n le_rfl).mono fun i h => le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 z)
  linarith [mul_le_mul_of_nonneg_right big (sub_nonneg.2 (rk_mono (anti i ac))),
    mul_le_mul_of_nonneg_left (rk_mono (anti i (inf_le_left : f (lo (2 * n)) ≤ C))) p]

theorem Good.glue (a : Good P l L d e) (b : Good Q l L d e) (p : 0 ≤ e) (lt : e < e') (k : IsCompact K) {f : G → ℝ} (c : Continuous f)
    (s : ∀ g g', f g ≠ f g' → ∃ P Q, g ∈ base P ∧ g' ∈ base Q ∧ Apart P Q l L) (x : ∀ g ∈ K, f g < 1 → g ∈ base P)
    (y : ∀ g ∈ K, 0 < f g → g ∈ base Q) : ∃ P, K ⊆ base P ∧ Good P l L d e' := by
  obtain ⟨t, mono, mem, -⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  choose lo hi u v s using fun n => exists_apart anti (k.inter_right (isClosed_le c (continuous_const (y := t n))))
    (k.inter_right (isClosed_le (continuous_const (y := t (n + 1))) c)) fun g m g' m' => s g g' (m.2.out.trans_lt ((mono n.lt_add_one).trans_le m'.2)).ne
  obtain ⟨n, big⟩ := exists_nat_gt (e / (e' - e))
  have cover m : ∃ R, K ⊆ base R ∧ ∀ j < m, R ≤ lo (j + 1) ⊓ P ⊔ hi j ⊓ Q := by
    induction m with
    | zero => simpa using exists_base k
    | succ m h =>
      obtain ⟨R, r, h⟩ := h
      refine ⟨R ⊓ (lo (m + 1) ⊓ P ⊔ hi m ⊓ Q), fun g z => ?_, Nat.forall_lt_succ_right.2 ⟨fun j l => inf_le_left.trans (h j l), inf_le_right⟩⟩
      simp only [base_inf, base_sup]
      exact ⟨r z, (le_total (f g) (t (m + 1))).imp (fun h => ⟨u _ ⟨z, h⟩, x g z (h.trans_lt (mem _).2)⟩) fun h => ⟨v _ ⟨z, h⟩, y g z ((mem _).1.trans_le h)⟩⟩
  exact (cover (2 * n + 1)).imp fun R h => ⟨h.1, good_of_cuts anti add p (Nat.cast_pos.1 ((div_nonneg p (sub_pos.2 lt).le).trans_lt big))
    (by linarith [(div_lt_iff₀ (sub_pos.2 lt)).1 big]) (fun _ => a.mono anti inf_le_right le_rfl) (fun _ => b.mono anti inf_le_right le_rfl)
    (fun j => (s (j + 1)).mono anti inf_le_left inf_le_left) h.2⟩

theorem exists_good {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {π : G → Z} (c : Continuous π) (k : IsCompact V)
    (s : ∀ g g', π g ≠ π g' → ∃ P Q, g ∈ base P ∧ g' ∈ base Q ∧ Apart P Q l L) (p : 0 ≤ e)
    (h : ∀ g, ∃ P, V ∩ π ⁻¹' {π g} ⊆ base P ∧ Good P l L d e) : ∀ e' > e, ∃ P, V ⊆ base P ∧ Good P l L d e' := by
  suffices ∀ e' > e, ∃ P, V ∩ π ⁻¹' closure univ ⊆ base P ∧ Good P l L d e' by simpa
  have closed P : IsClosed (π '' (V \ base P)) := ((k.diff (isOpen_base P)).image c).isClosed
  refine isCompact_univ.induction_on (p := fun K => ∀ e' > e, ∃ P, V ∩ π ⁻¹' closure K ⊆ base P ∧ Good P l L d e')
    (fun e' lt => (h 1).imp fun P h => ⟨by simp, h.2.mono anti le_rfl lt.le⟩)
    (fun _ _ s h e' lt => (h e' lt).imp fun P h => ⟨.trans (by gcongr) h.1, h.2⟩) (fun K K' a b e' lt => ?_) fun z _ => ?_
  · obtain ⟨r, lo, hi⟩ := exists_between lt
    obtain ⟨P, x, a⟩ := a r lo; obtain ⟨Q, y, b⟩ := b r lo
    obtain ⟨f, u, v, -⟩ := exists_continuous_zero_one_of_isClosed (isClosed_closure (s := K)) (closed P)
      (disjoint_right.2 (by rintro _ ⟨g, m, rfl⟩ n; exact m.2 (x ⟨m.1, n⟩)))
    exact a.glue anti add b (p.trans lo.le) hi (k.inter_right (isClosed_closure.preimage c)) (f.continuous.comp c)
      (fun g g' n => s g g' fun e => n (congrArg f e)) (fun g m l => by_contra fun n => l.ne (v ⟨g, ⟨m.1, n⟩, rfl⟩))
      fun g m l => y ⟨m.1, (closure_union.le m.2).resolve_left fun n => l.ne' (u n)⟩
  obtain ⟨P, x, a⟩ : ∃ P, V ∩ π ⁻¹' {z} ⊆ base P ∧ Good P l L d e := by
    by_cases n : ∃ g, π g = z
    exacts [n.elim fun g e => e ▸ h g, (h 1).imp fun P h => ⟨fun g m => (n ⟨g, m.2⟩).elim, h.2⟩]
  obtain ⟨K, n, o, s⟩ := exists_mem_nhds_isClosed_subset ((closed P).compl_mem_nhds (x := z) fun ⟨g, m, e⟩ => m.2 (x ⟨m.1, e⟩))
  exact ⟨K, mem_nhdsWithin_of_mem_nhds n, fun e' lt =>
    ⟨P, fun g m => by_contra fun n => s (o.closure_subset m.2) ⟨g, ⟨m.1, n⟩, rfl⟩, a.mono anti le_rfl lt.le⟩⟩

end SteinbergForms.Twin
