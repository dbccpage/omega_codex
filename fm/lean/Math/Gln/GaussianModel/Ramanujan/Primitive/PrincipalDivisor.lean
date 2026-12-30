import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Atlas
import Gln.GaussianModel.Ramanujan.Primitive.OrderOfVanishing

namespace RamanujanBound.Primitive

open Variety

variable {k Φ : Type} [Field k] {X : Variety k} {R : Subalgebra k (Φ → k)} (U U' : X.Placing R) {x y x' y' : X.Point} {g : X.G} {φ ψ : Φ → k}

structure Covers (x : X.Point) : Prop where
  atlas : U.IsAtlas
  le (w) : x ≤ U.pt w
  exists_ne {y : X.Point} {a} : x ≤ y → a ∉ y.ideal → ∃ w, y ≤ U.pt w ∧ U.val w a ≠ 0

def HasWeight (g : X.G) (φ : Φ → k) : Prop := φ ∈ R ∧ ∀ w w', U.pt w = U.pt w' → φ w' = U.scale w w' g * φ w

def HasOrder (x y : X.Point) (φ : Φ → k) (n : ℕ) : Prop :=
  ∃ a b : X.Form, a.val ∉ x.ideal ∧ b.val ∉ y.ideal ∧ (∀ w, φ w * U.val w b.val = U.val w a.val) ∧ x.order y a.val = n

def proper (x : X.Point) : Submonoid (Φ → k) where
  carrier := {φ | φ ∈ R ∧ ∃ T, IsClosed T ∧ x ∉ T ∧ ∀ w, φ w = 0 ↔ U.pt w ∈ T}
  one_mem' := ⟨R.one_mem, ∅, by simp⟩
  mul_mem' := fun ⟨m, _, c, n, e⟩ ⟨m', _, c', n', e'⟩ => ⟨R.mul_mem m m', _, c.union c', by simp [n, n'], by simp [e, e']⟩

variable {U U'}

theorem notMem_of_val {w a} (l : y ≤ U.pt w) (h : U.val w a ≠ 0) : a ∉ y.ideal :=
  fun m => h (le_of_forms (J := RingHom.ker (U.val w)) (fun s => (U.mem_pt w s).1) (l m))

theorem Covers.mem_iff (h : Covers U x) {a} : a ∈ x.ideal ↔ ∀ w, U.val w a = 0 :=
  ⟨fun m w => not_not.1 fun n => notMem_of_val (h.le w) n m, fun z => not_not.1 fun n => let ⟨w, _, n⟩ := h.exists_ne le_rfl n; n (z w)⟩

theorem Covers.exists_notMem (h : Covers U x) (l : x ≤ y) {T a} (c : IsClosed T) (n : y ∉ T) (n' : a ∉ y.ideal) :
    ∃ w, y ≤ U.pt w ∧ U.pt w ∉ T ∧ U.val w a ≠ 0 := by
  obtain ⟨_, c, rfl⟩ := isClosed_induced_iff.1 c
  obtain ⟨S, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).1 ‹_›
  obtain ⟨b, m, n⟩ := Set.not_subset.1 n
  obtain ⟨w, l, n⟩ := h.exists_ne l (y.isPrime.mul_notMem n n')
  rw [map_mul, mul_ne_zero_iff] at n
  exact ⟨w, l, fun z => notMem_of_val le_rfl n.1 (z m), n.2⟩

variable (U) in
theorem hasWeight_val (s : X.Form) : HasWeight U s.deg (U.val · s.val) := ⟨U.regular _, fun _ _ => U.val_scale s⟩

variable [X.Projective]

theorem exists_units (x : X.Point) (g : X.G) : ∃ a b : X.Form, a.val ∉ x.ideal ∧ b.val ∉ x.ideal ∧ a.deg = g + b.deg := by
  obtain ⟨h, P⟩ := Projective.exists_polarises (X := X)
  obtain ⟨n, ⟨a, ha, na⟩, b, hb, nb⟩ := ((P.ample x g).and (P.ample x 0)).exists
  exact ⟨⟨_, a, ha⟩, ⟨_, b, hb⟩, na, nb, by simp⟩

theorem HasWeight.exists_of_section (h : HasWeight U g φ) {s f : X.Form} {σ v} {n : ℕ} (hσ : U.IsSection s σ) (ne : U.val v s.val ≠ 0)
    (d : f.deg = n • s.deg) (e : ∀ w, U.val w s.val ≠ 0 → φ (σ w) * U.val w s.val ^ n = U.val w f.val) : ∃ b c : X.Form,
      U.val v b.val ≠ 0 ∧ U.val v c.val ≠ 0 ∧ (c * f).deg = g + b.deg ∧ ∀ w, φ w * U.val w b.val = U.val w (c * f).val := by
  obtain ⟨t, u, t0, u0, deg⟩ := exists_units (U.pt v) g
  obtain ⟨i, t', mt, et⟩ := hσ.regular (U.regular t.val)
  obtain ⟨j, u', mu, eu⟩ := hσ.regular (U.regular u.val)
  have t1 := hσ.pt ne ▸ t0
  have u1 := hσ.pt ne ▸ u0
  rw [U.mem_pt] at t0 u0 t1 u1
  refine ⟨u * ⟨_, t', mt⟩ * s ^ (n + j + 1), t * ⟨_, u', mu⟩ * s ^ (i + 1), by simp [← et v ne, ne, u0, t1],
    by simp [← eu v ne, ne, t0, u1], ?_, fun w => ?_⟩
  · simp only [Form.deg_mul, Form.deg_pow, d, deg]; module
  by_cases z : U.val w s.val = 0
  · simp [z]
  have same := (hσ.pt z).symm
  simp only [Form.val_mul, Form.val_pow, map_mul, map_pow, ← e w z, ← et w z, ← eu w z, U.val_scale _ same, h.2 _ _ same, deg,
    AddChar.map_add_eq_mul]
  ring

theorem HasWeight.exists_ratio (h : HasWeight U g φ) (atlas : U.IsAtlas) (v : Φ) :
    ∃ a b : X.Form, U.val v b.val ≠ 0 ∧ a.deg = g + b.deg ∧ ∀ w, φ w * U.val w b.val = U.val w a.val := by
  obtain ⟨s, σ, hσ, ne, -⟩ := atlas v
  obtain ⟨n, f, m, e⟩ := hσ.regular h.1
  obtain ⟨b, c, b0, -, e⟩ := h.exists_of_section (f := ⟨_, f, m⟩) hσ ne rfl e
  exact ⟨_, b, b0, e⟩

theorem Covers.exists_orders (h : Covers U x) (cov : x ⋖ y) : ∃ ord : proper U x → ℕ, (∀ φ ψ, ord (φ * ψ) = ord φ + ord ψ) ∧
    (∀ φ, ord φ = 0 ↔ ∃ w, y ≤ U.pt w ∧ φ.1 w ≠ 0) ∧ ∀ g (φ : proper U x), HasWeight U g φ → HasOrder U x y φ (ord φ) := by
  obtain ⟨v, l, -⟩ := h.exists_ne cov.le y.ideal.one_notMem
  obtain ⟨s, σ, hσ, ne, -⟩ := h.atlas v
  have s0 := notMem_of_val l ne
  have (φ : proper U x) : ∃ (n : ℕ) (f : X.Form), f.deg = n • s.deg ∧ ∀ w, U.val w s.val ≠ 0 → φ.1 (σ w) * U.val w s.val ^ n = U.val w f.val :=
    let ⟨n, f, m, e⟩ := hσ.regular φ.2.1; ⟨n, ⟨_, f, m⟩, rfl, e⟩
  choose n f d e using this
  have key (φ : proper U x) {z} (a : x ≤ z) (b : z ≤ y) : (f φ).val ∉ z.ideal ↔ ∃ w, z ≤ U.pt w ∧ φ.1 w ≠ 0 := by
    obtain ⟨T, c, -, t⟩ := φ.2.2
    have zero {w} (ne : U.val w s.val ≠ 0) : U.val w (f φ).val = 0 ↔ U.pt w ∈ T := by simp [← e φ w ne, ne, t, hσ.pt ne]
    refine ⟨fun n => ?_, fun ⟨w, l, n⟩ => ?_⟩
    · obtain ⟨w, l, n⟩ := h.exists_ne a (z.isPrime.mul_notMem n (notMem_of_le b s0))
      rw [map_mul, mul_ne_zero_iff] at n
      exact ⟨w, l, fun z => n.1 ((zero n.2).2 ((t w).1 z))⟩
    · obtain ⟨w, l, n, ne⟩ := h.exists_notMem a c (fun m => n ((t w).2 (Point.mem_of_isClosed c m l))) (notMem_of_le b s0)
      exact notMem_of_val l (mt (zero ne).1 n)
  have f0 (φ : proper U x) : (f φ).val ∉ x.ideal := (key φ le_rfl cov.le).2 <| by
    obtain ⟨T, c, n, t⟩ := φ.2.2
    simpa [t] using h.exists_notMem le_rfl c n x.ideal.one_notMem
  have pow (n : ℕ) : (s ^ n).val ∉ y.ideal := y.ideal.primeCompl.pow_mem s0 n
  refine ⟨fun φ => x.order y (f φ).val, fun φ ψ => ?_, fun φ => (order_eq_zero cov (f0 φ)).trans (key φ cov.le le_rfl), fun g φ hφ => ?_⟩
  · dsimp only
    rw [← order_mul cov (f0 φ) (f0 ψ), ← order_unit_mul cov (pow (n φ + n ψ + 1)) (f0 _),
      ← order_unit_mul (t := f φ * f ψ) cov (pow (n (φ * ψ) + 1)) (x.isPrime.mul_notMem (f0 φ) (f0 ψ))]
    refine order_congr (h.mem_iff.2 fun w => ?_)
    by_cases z : U.val w s.val = 0
    · simp [z]
    · simp [← e _ w z]; ring
  obtain ⟨b, c, b0, c0, -, e⟩ := hφ.exists_of_section hσ ne (d φ) (e φ)
  exact ⟨_, b, x.isPrime.mul_notMem (notMem_of_val (h.le v) c0) (f0 φ), notMem_of_val l b0, e, order_unit_mul cov (notMem_of_val l c0) (f0 φ)⟩

theorem exists_fraction (atlas : U'.IsAtlas) (same : ∀ s : X.Form, HasWeight U' s.deg (U.val · s.val)) (v : Φ) (a : X.A) :
    ∃ c d, U'.val v d ≠ 0 ∧ ∀ w, U.val w a * U'.val w d = U'.val w c := by
  induction a using X.O.induction with
  | mem g a m => obtain ⟨c, d, n, -, e⟩ := (same ⟨g, a, m⟩).exists_ratio atlas v; exact ⟨_, _, n, e⟩
  | add a b p q =>
    obtain ⟨⟨c, d, n, e⟩, c', d', n', e'⟩ := And.intro p q
    exact ⟨c * d' + c' * d, d * d', by simp [n, n'], fun w => by simp only [map_add, map_mul, ← e, ← e']; ring⟩

theorem HasOrder.transfer [IsDomain R] {n : ℕ} (o : HasOrder U x y φ n) (h : Covers U x) (h' : Covers U' x') (l : x ≤ y) (l' : x' ≤ y')
    (same : HasWeight U = HasWeight U') (corr : ∀ w, y ≤ U.pt w ↔ y' ≤ U'.pt w) (hφ : HasWeight U' g φ) : HasOrder U' x' y' φ n := by
  let f (U : X.Placing R) : X.A →+* R := (RingHom.pi fun w => (U.val w).toRingHom).codRestrict R U.regular
  have ker {U x} (h : Covers U x) : RingHom.ker (f U) = x.ideal := Ideal.ext fun a => (Subtype.ext_iff.trans funext_iff).trans h.mem_iff.symm
  have H {U U' : X.Placing R} {x y x' y'} (h : Covers U x) (h' : Covers U' x') (l : x ≤ y) (l' : x' ≤ y') (same : HasWeight U = HasWeight U')
      (corr : ∀ w, y ≤ U.pt w ↔ y' ≤ U'.pt w) (a) : ∃ c, ∃ d ∉ y'.ideal, (a ∉ y.ideal → c ∉ y'.ideal) ∧ f U a * f U' d = f U' c := by
    obtain ⟨v, lv, -⟩ := h'.exists_ne l' y'.ideal.one_notMem
    obtain ⟨c, d, d0, e⟩ := exists_fraction (U := U) h'.atlas (same ▸ hasWeight_val U) v a
    refine ⟨c, d, notMem_of_val lv d0, fun a0 => ?_, Subtype.ext (funext e)⟩
    obtain ⟨u, lu, d0⟩ := h'.exists_ne l' (notMem_of_val lv d0)
    obtain ⟨c', d', d1, e'⟩ := exists_fraction (U := U') h.atlas (same ▸ hasWeight_val U') u d
    obtain ⟨w, lw, n⟩ := h.exists_ne l (y.isPrime.mul_notMem a0 (notMem_of_val ((corr u).2 lu) (e' u ▸ mul_ne_zero d0 d1)))
    exact notMem_of_val ((corr w).1 lw) (by rw [map_mul, ← e'] at n; rw [← e]; grind)
  obtain ⟨a, b, a0, b0, e, rfl⟩ := o
  obtain ⟨v, lv, -⟩ := h'.exists_ne l' y'.ideal.one_notMem
  obtain ⟨a', b', b1, -, e'⟩ := hφ.exists_ratio h'.atlas v
  have b1 := notMem_of_val lv b1
  have : f U a.val * f U' b'.val = f U' a'.val * f U b.val := Subtype.ext <| funext fun w => by
    change U.val w _ * U'.val w _ = U'.val w _ * U.val w _
    rw [← e, ← e']; ring
  refine ⟨a', b', fun z => mul_ne_zero (fun z => a0 ((ker h).le z)) (fun z => b1 (l' ((ker h').le z))) (this.trans ?_), b1, e',
    (order_eq_of_local (ker h) (ker h') l l' (H h h' l l' same corr) (H h' h l' l same.symm fun w => (corr w).symm) b0 b1 this).symm⟩
  exact mul_eq_zero_of_left ((ker h').ge z) _

variable {Γ M ι : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {C : X.Covering Γ} {ρ : Representation ℂ Γ M} {p : ℕ} [CharP k p]
  [Fact p.Prime] [C.Smooth] [IsAlgClosed k] [X.Integral]

theorem Covers.chern_eq_sum (h : Covers U x) (hx : x ∈ C.Z) (hφ : HasWeight U g φ) {S : Finset ι} {y : ι → X.Point} {n : ι → ℕ}
    (inj : Set.InjOn y S) (cov : ∀ d ∈ S, x ⋖ y d) (o : ∀ d ∈ S, HasOrder U x (y d) φ (n d)) (zeros : ∀ w, φ w = 0 → ∃ d ∈ S, y d ≤ U.pt w)
    (m : M) : Test.chern g (C.cyc ρ x m) = ∑ d ∈ S, n d • C.cyc ρ (y d) (C.spread ρ x m (y d)) := by
  classical
  have away {z} (l : x ≤ z) (n : ∀ d ∈ S, ¬y d ≤ z) : ∃ a b : X.Form, a.val ∉ z.ideal ∧ b.val ∉ z.ideal ∧ a.deg = g + b.deg ∧
      ∀ w, φ w * U.val w b.val = U.val w a.val := by
    obtain ⟨w, l, n, -⟩ := h.exists_notMem l (isClosed_biUnion_finset (s := S) fun d _ => isClosed_Ici (a := y d)) (by simpa) z.ideal.one_notMem
    obtain ⟨a, b, b0, d, e⟩ := hφ.exists_ratio h.atlas w
    exact ⟨a, b, notMem_of_val l (e w ▸ mul_ne_zero (fun z => n (by simpa using zeros w z)) b0), notMem_of_val l b0, d, e⟩
  obtain ⟨a, b, a0, b0, deg, e⟩ := away le_rfl fun d m => (cov d m).lt.not_ge
  have order {z n} (c : x ⋖ z) (o : HasOrder U x z φ n) : x.order z a.val = n + x.order z b.val := by
    obtain ⟨a', b', a1, b1, e', rfl⟩ := o
    rw [← order_mul c a1 b0, ← order_unit_mul c b1 a0]
    exact order_congr (h.mem_iff.2 fun w => by simp [← e, ← e']; ring)
  let T := S.image y ∪ (finite_divisors (s := a * b) (x.isPrime.mul_notMem a0 b0)).toFinset
  have covT {z} (m : z ∈ T) : x ⋖ z := by simp only [T] at m; aesop
  have sum {s : X.Form} (n : s.val ∉ x.ideal) (d : s.val ∣ (a * b).val) :
      Test.chern s.deg (C.cyc ρ x m) = ∑ z ∈ T, x.order z s.val • C.cyc ρ z (C.spread ρ x m z) :=
    (Covering.chern_cyc hx s n m).trans <| finsum_cond_eq_sum_of_cond_iff _ fun ne => ⟨fun c => Finset.mem_union_right _ <|
      (Set.Finite.mem_toFinset _).2 ⟨c, Ideal.mem_of_dvd _ d (not_not.1 fun z => ne (by rw [(order_eq_zero c n).2 z, zero_smul]))⟩, covT⟩
  have := sum a0 (dvd_mul_right ..)
  rw [deg, Test.chern_add, LinearMap.add_apply, sum b0 (dvd_mul_left ..), ← eq_sub_iff_add_eq, ← Finset.sum_sub_distrib] at this
  rw [this, eq_comm]
  refine Finset.sum_of_injOn y inj (fun d m => Finset.mem_union_left _ (Finset.mem_image_of_mem _ m)) (fun z m n => ?_) fun d m => ?_
  · obtain ⟨a', b', a1, b1, -, e'⟩ := away (covT m).le fun d h l => n ⟨d, h, eq_of_le_of_not_lt l ((covT m).2 (cov d h).lt)⟩
    have a2 := notMem_of_le (covT m).le a1
    simp [order (covT m) ⟨a', b', a2, b1, e', (order_eq_zero (covT m) a2).2 a1⟩]
  · simp [order (cov d m) (o d m), add_smul]

end RamanujanBound.Primitive
