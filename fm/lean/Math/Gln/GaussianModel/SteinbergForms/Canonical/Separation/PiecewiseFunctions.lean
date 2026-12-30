import Gln.GaussianModel.SteinbergForms.Canonical.Separation.Defs

noncomputable section
namespace SteinbergForms.Canonical.FunctionFieldWithConstants
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub PairedFactors Finset

variable {K : Lin} [Tensor K] [ValuedField K] {P ι α : Type} [Finite ι] {𝓐 : FunctionFieldWithConstants K P} {w : Weight P} {S T : Set P} {θ ε : ℝ}

theorem Mem.inf_const {A : P → K.Sub ι} (h : 𝓐.Mem A) (X) : 𝓐.Mem fun y => A y ⊓ X := 𝓐.inf h (𝓐.const X)

protected theorem Mem.relImage [Finite α] {A : P → K.Sub ι} (h : 𝓐.Mem A) (R : K.Sub (ι ⊕ α)) : 𝓐.Mem fun y => R.relImage (A y) := 𝓐.map _ ((𝓐.comap _ h).inf_const R)

protected theorem Mem.preimage [Finite α] {A : P → K.Sub ι} (h : 𝓐.Mem A) (f : K.Map α ι) : 𝓐.Mem fun y => f.preimage (A y) := 𝓐.map _ ((𝓐.comap _ h).inf_const _)

protected theorem Mem.pow {A} (h : 𝓐.Mem A) : 𝓐.Mem fun y => (A y).pow ι := by
  have := Fintype.ofFinite ι
  have (s : Finset ι) : 𝓐.Mem fun y => s.inf fun i => (A y).comap (.pull fun _ => i) := s.cons_induction (𝓐.const ⊤) fun i _ _ k => by simpa using 𝓐.inf (𝓐.comap _ h) k
  convert this univ using 2; ext; simp [Function.comp_def]

def span (s : Set (P → K.Sub Unit)) (move : ∀ g, ∀ A ∈ s, (GaussianFoundations.perm g <| A ·) ∈ s) (on : ∀ A ∈ s, ∃ S : Set Site, S.Countable ∧ ∀ y, On S (A y)) : FunctionFieldWithConstants K P where
  Mem {ι} _ B := ∃ (κ : Type) (_ : Finite κ) (A : κ → s) (R : K.Sub (κ × Unit ⊕ ι)), (fun y => R.relImage (.pi fun k => (A k).1 y)) = B
  const X := ⟨Empty, inferInstance, nofun, X.comap .snd, by ext; simp [Lin.Sub.Rel]⟩
  inf := by
    rintro ι _ _ _ ⟨κ, _, A, R, rfl⟩ ⟨μ, _, B, Q, rfl⟩
    refine ⟨κ ⊕ μ, inferInstance, Sum.elim A B, R.comap (.prod (.pull (Prod.map .inl id)) 1) ⊓ Q.comap (.prod (.pull (Prod.map .inr id)) 1), ?_⟩
    ext; simp only [mem_relImage, Lin.Sub.mem_inf]
    exact ⟨fun ⟨v, m, r⟩ => ⟨⟨v ∘ Prod.map .inl id, by simp_all [Lin.Sub.Rel, Function.comp_def]⟩, v ∘ Prod.map .inr id, by simp_all [Lin.Sub.Rel, Function.comp_def]⟩,
      fun ⟨⟨u, a⟩, v, b⟩ => ⟨fun p => p.1.elim (fun k => u (k, p.2)) fun k => v (k, p.2), by simp_all [Lin.Sub.Rel, Function.comp_def]⟩⟩
  map := by
    rintro ι μ _ _ _ f ⟨κ, _, A, R, rfl⟩
    refine ⟨κ, ‹_›, A, R.map (.prod 1 f), ?_⟩
    ext y z; simp only [relImage, Lin.Sub.mem_map, Lin.Sub.mem_inf, mem_comap]
    constructor
    · rintro ⟨_, ⟨b, v, m, rfl⟩, e⟩; exact ⟨_, ⟨v, ⟨by simpa using b, m⟩, rfl⟩, by simpa using e⟩
    · rintro ⟨_, ⟨v, ⟨b, m⟩, rfl⟩, e⟩; exact ⟨(Mat.prod 1 f).app v, ⟨by simpa using b, v, m, rfl⟩, by simpa using e⟩
  comap f := fun ⟨κ, _, A, R, e⟩ => ⟨κ, ‹_›, A, R.comap (.prod 1 f), by ext; simp [← e, Lin.Sub.Rel]⟩
  perm g := fun ⟨κ, _, A, R, e⟩ => ⟨κ, ‹_›, fun k => ⟨_, move g _ (A k).2⟩, GaussianFoundations.perm g R, by simp [← e]⟩
  exists_on := by
    rintro ι _ _ ⟨κ, _, A, R, rfl⟩
    choose S c o using fun k => on _ (A k).2
    obtain ⟨T, t, r⟩ := GaussianFoundations.exists_on R
    exact ⟨_, t.union (Set.countable_iUnion c), fun y => Class.relImage _ (On.inl r) (Class.pi _ fun k => On.inr (On.mono (o k y) (Set.subset_iUnion S k)))⟩

omit [ValuedField K] in
theorem mem_span {s : Set (P → K.Sub Unit)} {m o A} (h : A ∈ s) : (span s m o).Mem A := by
  refine ⟨Unit, inferInstance, fun _ => ⟨A, h⟩, (Lin.Map.ofMat (.pull ((), ·))).graph, ?_⟩
  ext y x; change x ∈ Lin.Map.image _ _ ↔ _; rw [Lin.Map.mem_image]
  exact ⟨fun ⟨v, a, b⟩ => by simp_all [Function.comp_def], fun a => ⟨x ∘ Prod.snd, by simpa [Function.comp_def]⟩⟩

theorem dep_sup_le {M M' : K.Mod ι} (i : M ≤ ball 0) (j : M' ≤ ball 0) (N) : dep θ (M ⊔ M') N ≤ dep θ M N + dep θ M' N := by
  rw [dep_split le_sup_right j]
  exact add_le_add_left ((dep_le_of_le (sup_le_sup_left (le_sup_of_le_right le_sup_left) _) i).trans (dep_mono le_rfl le_sup_right)) _

theorem dep_finsetSup_le {M : α → K.Mod ι} (i : ∀ a, M a ≤ ball 0) (s : Finset α) (N) : dep θ (s.sup M) N ≤ ∑ a ∈ s, dep θ (M a) N :=
  s.cons_induction (dep_of_le (by simp)).le fun a s _ h => by grw [sup_cons, sum_cons, dep_sup_le (i a) (Finset.sup_le fun a _ => i a), h]

theorem dep_pow_eq (I J : K.Mod Unit) : dep θ (I.pow ι) (J.pow ι) = Nat.card ι * dep θ I J := by
  rw [dep, dep, ← len_pow _ _ ((within_ball inf_le_right θ).trans_le le_sup_left), pow_inf, pow_sup]; simp

theorem separates_univ : 𝓐.Separates w .univ := fun θ _ ε p => ⟨_, .const (ball 0), fun _ => le_rfl, by simpa [dep_of_le (inf_le_left.trans le_sup_right)] using p.le⟩

theorem Separates.inter (h : 𝓐.Separates w S) (k : 𝓐.Separates w T) : 𝓐.Separates w (S ∩ T) := fun θ p ε e => by
  obtain ⟨I, i, u, h⟩ := h θ p _ (half_pos e)
  obtain ⟨J, j, -, k⟩ := k θ p _ (half_pos e)
  refine ⟨_, ((Lat.const (ball θ)).sup i).inf ((Lat.const (ball θ)).sup j), fun y => inf_le_left.trans (_root_.sup_le (ball_le_ball p.le) (u y)), ?_⟩
  refine le_trans ?_ ((add_le_add h k).trans_eq (add_halves ε))
  rw [← Weight.map_add]; refine w.mono fun y => ?_
  have a : dep θ (ball 0) ((ball θ ⊔ I y) ⊓ (ball θ ⊔ J y)) ≤ dep θ (ball 0) (I y) + dep θ (ball 0) (J y) := by grw [dep_inf, inf_le_left]
  have b : dep θ ((ball θ ⊔ I y) ⊓ (ball θ ⊔ J y)) ⊥ ≤ dep θ (I y) ⊥ := by grw [inf_le_left, dep_ball_sup p.le]
  have c : dep θ ((ball θ ⊔ I y) ⊓ (ball θ ⊔ J y)) ⊥ ≤ dep θ (J y) ⊥ := by grw [inf_le_right, dep_ball_sup p.le]
  by_cases s : y ∈ S <;> by_cases t : y ∈ T <;> simp only [Set.mem_inter_iff, s, t, and_true, and_false, ↓reduceIte] <;>
    linarith [dep_nonneg θ (ball 0) (I y), dep_nonneg θ (ball 0) (J y), dep_nonneg θ (J y) ⊥]

variable (𝓐 w) in
def piecewise : FunctionFieldWithConstants K P where
  Mem B := ∃ (J : Type) (_ : Finite J) (π : P → J) (A : J → _), (∀ j, 𝓐.Separates w {y | π y = j}) ∧ (∀ j, 𝓐.Mem (A j)) ∧ ∀ y, B y = A (π y) y
  const X := ⟨Unit, inferInstance, default, _, by simp [separates_univ], fun _ => 𝓐.const X, fun _ => rfl⟩
  inf := fun ⟨_, _, π, A, s, a, e⟩ ⟨_, _, ρ, B, t, b, f⟩ =>
    ⟨_, inferInstance, fun y => (π y, ρ y), _, fun j => by simpa [Prod.ext_iff, Set.inter_def] using (s j.1).inter (t j.2), fun j => 𝓐.inf (a j.1) (b j.2), by simp [e, f]⟩
  map f := fun ⟨J, _, π, _, s, a, e⟩ => ⟨J, ‹_›, π, _, s, fun j => 𝓐.map f (a j), by simp [e]⟩
  comap f := fun ⟨J, _, π, _, s, a, e⟩ => ⟨J, ‹_›, π, _, s, fun j => 𝓐.comap f (a j), by simp [e]⟩
  perm g := fun ⟨J, _, π, _, s, a, e⟩ => ⟨J, ‹_›, π, _, s, fun j => 𝓐.perm g (a j), by simp [e]⟩
  exists_on := fun ⟨_, _, π, _, _, a, e⟩ => by
    choose S c o using fun j => 𝓐.exists_on (a j)
    exact ⟨_, Set.countable_iUnion c, fun y => e y ▸ On.mono (o _ y) (Set.subset_iUnion S _)⟩

theorem Mem.piecewise {A : P → K.Sub ι} (a : 𝓐.Mem A) : (𝓐.piecewise w).Mem A :=
  ⟨Unit, inferInstance, default, _, by simp [separates_univ], fun _ => a, fun _ => rfl⟩

theorem piecewise_ite [DecidablePred (· ∈ S)] {A B : P → K.Sub ι} (s : 𝓐.Separates w S) (t : 𝓐.Separates w Sᶜ) (a : 𝓐.Mem A) (b : 𝓐.Mem B) :
    (𝓐.piecewise w).Mem fun y => if y ∈ S then A y else B y :=
  ⟨Bool, inferInstance, (· ∈ S), (cond · A B), by simpa using ⟨t, s⟩, by simp [a, b], fun y => by by_cases y ∈ S <;> simp [*]⟩

theorem Lat.exists_comap {H : P → K.Mod ι} (h : 𝓐.Lat H) (θ) :
    ∃ (κ : Type) (_ : Finite κ) (G : P → K.Sub (ι ⊕ κ)), 𝓐.Mem G ∧ ∀ y, (ball θ ⊔ sub (G y)).comap .inl = ball θ ⊔ H y := by
  obtain ⟨κ, _, A, a, e⟩ := h.twist (-θ)
  refine ⟨κ, ‹_›, _, 𝓐.comap (.pull Sum.swap) a, fun y => ?_⟩
  have e : (sub (A y)).relImage (ball θ) = H y := by simpa using congr(twist θ ($e y))
  have m (v : ι ⊕ κ → _) : v ∈ sub ((A y).comap (.pull Sum.swap)) ↔ (sub (A y)).Rel (v ∘ .inr) (v ∘ .inl) := by
    rw [Lin.Sub.Rel, Hom.map_comap, mem_comap]; congr!; ext (_ | _) <;> simp
  ext x; rw [← e, ← ball_prod]; simp only [mem_comap, Lin.Sub.mem_sup, mem_relImage, m]
  constructor
  · rintro ⟨u, b, v, r, e⟩
    obtain rfl := eq_sub_of_add_eq' e
    exact ⟨u ∘ .inl, by simpa using! b.1, _, ⟨_, neg_mem_iff.1 (by simpa [Pi.neg_def] using b.2), r⟩, by ext; simp⟩
  · rintro ⟨u, b, v, ⟨k, c, r⟩, rfl⟩
    exact ⟨Sum.elim u (-k), by simp [-ball_prod, b, c], Sum.elim v k, r, by ext (_ | _) <;> simp⟩

theorem Mem.exists_comap {B : P → K.Sub ι} (h : (𝓐.piecewise w).Mem B) (p : 0 < θ) (e : 0 < ε) :
    ∃ (κ : Type) (_ : Finite κ) (G : P → K.Sub (ι ⊕ κ)), 𝓐.Mem G ∧ (w fun y => gap θ ((ball θ ⊔ sub (G y)).comap .inl) (sub (B y))) ≤ ε := by
  classical
  obtain ⟨J, _, π, A, s, a, eq⟩ := h
  have := Fintype.ofFinite J
  obtain ⟨η, z, small⟩ := exists_pos_mul_lt e (Nat.card ι * Fintype.card J)
  choose I i u s using fun j => s j θ p η z
  let H (j y) := (ball θ ⊔ sub (A j y)) ⊓ (ball θ ⊔ (I j y).pow ι)
  obtain ⟨κ, _, G, g, k⟩ := (Lat.finsetSup (H := H) (fun j => ((Lat.const _).sup (a j).lat).inf ((Lat.const _).sup (i j).pow)) univ).exists_comap θ
  replace s := sum_le_sum fun j (_ : j ∈ univ) => s j
  rw [← Weight.map_sum, sum_const, nsmul_eq_mul, card_univ] at s
  refine ⟨κ, ‹_›, G, g, ?_⟩
  grw [← small, mul_assoc, ← s, ← Weight.const_mul]
  refine w.mono fun y => ?_
  have b (j) : H j y ≤ ball 0 := inf_le_right.trans (_root_.sup_le (ball_le_ball p.le) (by grw [u]; simp))
  rw [k, (gap_ball p.le).1, eq, gap]
  grw [dep_finsetSup_le b, ← le_sup (f := (H · y)) (mem_univ (π y))]
  rw [← sum_ite_eq_of_mem univ (π y) (fun j => dep θ _ (H j y)) (mem_univ _), ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun j _ => ?_
  obtain rfl | n := eq_or_ne (π y) j
  · simp only [Set.mem_ofPred_eq, ↓reduceIte, ← dep_pow_eq]
    grw [dep_of_le (inf_le_left.trans inf_le_left), dep_inf, dep_of_le (inf_le_left.trans le_sup_right), le_top (a := _ ⊓ _)]; simp
  simp only [Set.mem_ofPred_eq, n, ↓reduceIte, ← dep_pow_eq, H]
  grw [inf_le_right, dep_ball_sup p.le, add_zero]; gcongr; simp

end SteinbergForms.Canonical.FunctionFieldWithConstants
