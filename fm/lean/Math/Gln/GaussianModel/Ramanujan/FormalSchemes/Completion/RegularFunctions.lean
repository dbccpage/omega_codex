import Gln.GaussianModel.Ramanujan.FormalSchemes.Completion.AffineSections
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems
import Gln.GaussianModel.Ramanujan.Variety.Points.LargeDegrees
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.WeakLefschetz

namespace RamanujanBound.Formal

open TopologicalSpace Filter Variety

variable {k : Type} [Field k] {m n e : ℕ}

theorem Rings.Regular.product {𝔛 : Rings k} {a b : 𝔛.Z → k} (h : 𝔛.Regular m a) (h' : 𝔛.Regular n b) : 𝔛.Regular (m + n) (a * b) := fun x =>
  let ⟨U, u, _, a, e⟩ := h x; let ⟨V, v, _, b, e'⟩ := h' x
  ⟨U ⊓ V, ⟨u, v⟩, _, SetLike.mul_mem_graded (𝔛.res_mem inf_le_left a) (𝔛.res_mem inf_le_right b), by simp [e, e']⟩

theorem Rings.Regular.power {𝔛 : Rings k} {b : 𝔛.Z → k} (h : 𝔛.Regular n b) (m : ℕ) : 𝔛.Regular (m * n) (b ^ m) := fun x =>
  let ⟨U, u, _, a, e⟩ := h x; ⟨U, u, _, SetLike.pow_mem_graded m a, by simp [e]⟩

namespace Example

variable {X : Variety k} [X.Projective] {I : Ideal X.A} [X.Homog I] (w : X.G ≃+ ℤ)

omit [X.Projective] [X.Homog I] in
theorem exists_pt {ξ : X.Point} (z : ξ ∈ X.zeros I) : ∃ x : Pt I, ξ ≤ x.1 :=
  let ⟨y, l, m⟩ := ξ.exists_isMax; ⟨⟨y, mem_zeros_of_le z l, m⟩, l⟩

include w in
theorem connected [X.Integral] (lef : X.WeakLefschetz₃ I) : ConnectedSpace (Pt I) := by
  classical
  refine connectedSpace_iff_clopen.2 ⟨lef.nonempty.elim fun _ z => (exists_pt z).nonempty, fun S c => ?_⟩
  let R (n : ℕ) (a m : X.A) := ∀ y : Pt I, (if y ∈ S then a else 0) - m ∈ y.1.near (I ^ n)
  have off {S : Set (Pt I)} (c : IsClopen S) {x} (h : x ∈ S) (n : ℕ) : ∃ s, x ∈ opens I s ∧ ∀ y ∉ S, s.val ∈ y.1.near (I ^ n) := by
    obtain ⟨s, -, hs, l⟩ := exists_opens (c.2.eventually_mem h)
    obtain ⟨m, e⟩ := exists_pow_mem_fil (N := n) (s := s) (SetLike.one_mem_graded (piece w ⟨Sᶜ, c.compl.2⟩)) fun y a b => absurd (l y a) b
    exact ⟨s ^ m, mt (x.1.isPrime.mem_of_pow_mem m) hs, fun y h => algebraMap_mem_small.1 (by
      rw [mul_one, ← map_pow] at e; exact mem_fil.1 e y h)⟩
  have cover (n) (x : Pt I) : ∃ s, x ∈ opens I s ∧ R n s.val (if x ∈ S then s.val else 0) := by
    by_cases h : x ∈ S
    · exact (off c h n).imp fun s e => ⟨e.1, fun y => by by_cases m : y ∈ S <;> simp [h, m, e.2]⟩
    · exact (off c.compl h n).imp fun s e => ⟨e.1, fun y => by by_cases m : y ∈ S <;> simp [h, m, e.2]⟩
  obtain ⟨F, hF⟩ := exists_formal (I := I) R (fun n _ z => (exists_pt z).elim fun x l => (cover n x).imp fun s h => ⟨mt (@l _) h.1, _, h.2⟩)
    fun n n' a b m m' le p q ξ z => by
      obtain ⟨x, l⟩ := exists_pt z
      obtain ⟨s, hs, e⟩ := sub_mem (Submodule.smul_mem _ a (Point.near_mono (Ideal.pow_le_pow_right le) (q x))) (Submodule.smul_mem _ b (p x))
      exact ⟨s, mt (@l _) hs, by simp only [smul_eq_mul, Ideal.mul_top] at e ⊢; convert e using 1; split_ifs <;> ring⟩
  refine or_iff_not_imp_right.2 fun n => Set.eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem S).1 n
  obtain ⟨n, jet⟩ := lef.exists_jet 0 x.2.1
  obtain ⟨⟨s, hs, a⟩, t, ht, b⟩ := And.intro (cover n x) (cover 1 y)
  obtain rfl := jet F (Mod.mem_formalDeg fun n _ z => (exists_pt z).elim fun x l => (cover n x).imp fun s h =>
    ⟨mt (@l _) h.1, _, by split_ifs <;> simp [s.mem], hF _ _ _ h.2⟩) _ hs _ (by simp [hx]) (hF _ _ _ a)
  obtain ⟨u, hu, e⟩ := (hF _ _ _ b).near rfl y.1
  exact y.1.isPrime.mul_notMem hu ht (y.2.1 (by simpa [hy] using e))

variable [IsAlgClosed k] {b : Pt I → k}

theorem regular_value {g : X.G} {a : X.A} (h : a ∈ X.deg g) (e : w g = n) : (rings I w).Regular n (value · a) := fun _ =>
  ⟨⊤, trivial, _, e ▸ toSec_mem w h, fun _ _ => ev_toSec ..⟩

variable {w}

theorem exists_value_mul (h : (rings I w).Regular n b) (ξ : X.Point) :
    ∃ s : X.Form, s.val ∉ ξ.ideal ∧ ∃ a ∈ X.deg (s.deg + w.symm n), ∀ y, value y a = value y s.val * b y := by
  by_cases z : ξ ∈ X.zeros I
  · obtain ⟨x, l⟩ := exists_pt z
    obtain ⟨U, m, f, hf, v⟩ := h x
    obtain ⟨s, hs, a, ha, e⟩ := exists_fraction_at hf 1 m
    obtain ⟨u, -, hu, le⟩ := exists_opens (U.2.eventually_mem m)
    refine ⟨u * s, mt (@l _) (x.1.isPrime.mul_notMem hu hs), _, X.mul_mem u.mem ha (by dsimp; abel), fun y => ?_⟩
    by_cases c : value y u.val = 0
    · simp [c]
    have m : y ∈ U := le y (value_ne_zero.1 c)
    have := ev_eq_zero m (mem_fil.1 e y m)
    simp only [map_sub, map_mul, ev_toSec, show ev m f = b y from v y m, sub_eq_zero] at this
    simp [mul_assoc, this]
  · obtain ⟨s, m, n⟩ := exists_form z
    exact ⟨s, n, 0, zero_mem _, fun y => by simp [value_of_mem (y.2.1 m)]⟩

variable (pol : X.Polarises (w.symm 1))
include pol

variable (I) in
theorem eventually_algebraic : ∀ᶠ n : ℕ in atTop, ∀ b : Pt I → k, (rings I w).Regular n b → ∃ a ∈ X.deg (n • w.symm 1), ∀ y, value y a = b y := by
  let J := X.vanishing (.range fun x : Pt I => x.1)
  refine (pol.eventually_good (X.O.quot J) 0).mono fun n good b h => ?_
  rw [zero_add] at good
  rw [show n • w.symm 1 = w.symm n from w.injective (by simp)] at good ⊢
  choose s hs a ha e using exists_value_mul h
  obtain ⟨c, glue⟩ := Variety.exists_glue (fun ξ => (s ξ).val) ((irr_le_radical_span s).2 fun ξ => ⟨ξ, hs ξ⟩) (fun ξ => X.toH _ (J.mkQ (a ξ))) fun i j => by
    simp only [← map_smul]
    exact congrArg _ <| (Submodule.Quotient.eq _).2 <| mem_vanishing.2 <| Set.forall_mem_range.2 fun y =>
      (value_eq_zero (sub_mem (X.mul_mem (s i).mem (ha j) rfl) (X.mul_mem (s j).mem (ha i)))).1 (by simp [e, mul_left_comm])
  obtain ⟨_, ⟨u, hu, rfl⟩, z⟩ := good.exists (((X.O.quot J).H 0).proj_mem _ c)
  refine ⟨u, hu, fun y => ?_⟩
  have := ((X.O.quot J).H 0).proj_add_smul (s y).mem (w.symm n) c
  rw [glue, Mod.proj_of_mem _ (by exact (X.O.quot J).toH.map_mem ⟨_, ha y, rfl⟩), ← z, ← map_smul, ← sub_eq_zero, ← map_sub] at this
  obtain ⟨t, ht, m⟩ := (Lefschetz₂.toCohomology_mk_eq_zero_iff (m := a y - (s y).val * u)).1 this y
  symm
  simpa [value_ne_zero.2 ht, e, sub_eq_zero, value_ne_zero.2 (hs y)] using value_of_mem (x := y) (mem_vanishing.1 m _ ⟨y, rfl⟩)

theorem eventually_sum {σ : Type} [Fintype σ] {s : σ → X.A} (hs : ∀ i, s i ∈ X.deg (e • w.symm 1)) (h : ∀ x : Pt I, ∃ i, value x (s i) ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ a ∈ X.deg ((n + e) • w.symm 1), ∃ v : σ → X.A, (∀ i, v i ∈ X.deg (n • w.symm 1)) ∧
      ∀ y : Pt I, value y a = ∑ i, value y (s i) * value y (v i) := by
  obtain ⟨c, t, span⟩ := exists_forms I.fg_of_isNoetherianRing
  refine (pol.eventually_smul X.O (s := Sum.elim (fun i => ⟨_, _, hs i⟩) t) (fun ξ => ?_) (e • w.symm 1)).mono fun n H a ha => ?_
  · by_contra! z
    obtain ⟨x, l⟩ := exists_pt (I := I) (span.ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => z (.inr j))))
    exact (h x).elim fun i n => n (value_of_mem (l (z (.inl i))))
  obtain ⟨v, m, rfl⟩ := H a (by rwa [← add_smul, add_comm])
  exact ⟨fun i => v (.inl i), fun i => by simpa using m (.inl i), fun y => by
    simp [fun j => value_of_mem (y.2.1 (span.le (Ideal.subset_span ⟨j, rfl⟩)))]⟩

theorem proper {σ : Type} [Fintype σ] {x : Pt I → k} {b : σ → Pt I → k} (he : 0 < e) (hn : 0 < n) (hx : (rings I w).Regular e x)
    (hb : ∀ a, (rings I w).Regular n (b a)) (h : ∀ z, ∃ a, b a z ≠ 0) :
    ∃ (m l : ℕ) (h : σ → Pt I → k), l + n = m * e ∧ (∀ a, (rings I w).Regular l (h a)) ∧ x ^ m = ∑ a, h a * b a := by
  obtain ⟨N, alg⟩ := eventually_atTop.1 (eventually_algebraic I pol)
  choose s hs v using fun a => alg _ (by nlinarith) _ ((hb a).power (N + 1))
  obtain ⟨M, sum⟩ := eventually_atTop.1 (eventually_sum (I := I) pol hs fun z => by simpa [v] using h z)
  obtain ⟨m, le⟩ : ∃ m, M + N + (N + 1) * n ≤ m * e := ⟨_, Nat.le_mul_of_pos_right _ he⟩
  obtain ⟨a, ha, va⟩ := alg _ (by omega) _ (hx.power m)
  obtain ⟨u, hu, z⟩ := sum (m * e - (N + 1) * n) (by omega) a (by rwa [Nat.sub_add_cancel (by omega)])
  refine ⟨m, m * e - (N + 1) * n + N * n, _, by rw [add_assoc, ← Nat.succ_mul]; exact Nat.sub_add_cancel (by omega),
    fun i => (regular_value w (hu i) (by simp)).product ((hb i).power N), funext fun y => ?_⟩
  rw [← va, z, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [v]; ring

theorem integral {σ : Type} [Fintype σ] {s : σ → X.A} (he : 0 < e) (hs : ∀ i, s i ∈ X.deg (e • w.symm 1)) (h : ∀ x : Pt I, ∃ i, value x (s i) ≠ 0)
    (hn : 0 < n) (hb : (rings I w).Regular n b) :
    IsIntegral (Algebra.adjoin k (.range fun i => onCone e fun x : Pt I => value x (s i))) (onCone n b) := by
  classical
  set R := Algebra.adjoin k (.range fun i => onCone e fun x : Pt I => value x (s i))
  have : IsNoetherianRing R := isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  obtain ⟨N, alg⟩ := eventually_atTop.1 (eventually_algebraic I pol)
  obtain ⟨M, sum⟩ := eventually_atTop.1 (eventually_sum pol hs h)
  let φ (n : ℕ) : X.A →ₗ[k] Pt I → Polynomial k := .pi fun x => Polynomial.monomial n ∘ₗ (value x).toLinearMap
  let V := ⨆ n : Fin (M + e), (X.deg (n.1 • w.symm 1)).map (φ n)
  have fg : (Submodule.span R (V : Set (Pt I → Polynomial k))).FG := (Submodule.fg_iSup _ fun n => (X.fg_deg _).map _ : V.FG).span
  have mem (n : ℕ) : ∀ a ∈ X.deg (n • w.symm 1), φ n a ∈ Submodule.span R (V : Set (Pt I → Polynomial k)) := by
    induction n using Nat.strong_induction_on with | _ n ih
    intro a ha
    by_cases l : n < M + e
    · exact Submodule.subset_span (Submodule.mem_iSup_of_mem ⟨n, l⟩ ⟨a, ha, rfl⟩)
    obtain ⟨n, rfl⟩ : ∃ m, n = m + e := ⟨n - e, by omega⟩
    obtain ⟨v, m, z⟩ := sum n (by omega) a ha
    convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) =>
      Submodule.smul_mem _ (⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : R) (ih n (by omega) _ (m i)) using 1
    funext y
    simp [φ, z, Subalgebra.smul_def, onCone, Polynomial.monomial_mul_monomial, add_comm]
  obtain ⟨a, ha, v⟩ := alg _ (by nlinarith) _ (hb.power (N + 1))
  refine .of_pow N.succ_pos (.of_mem_of_fg (Algebra.adjoin R {onCone n b ^ (N + 1)}) (fg.of_le ?_) _ (Algebra.subset_adjoin rfl))
  rw [Algebra.adjoin_eq_span, Submodule.span_le, ← Submonoid.powers_eq_closure]
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe]
  convert mem (j * ((N + 1) * n)) (a ^ j) (by rw [mul_smul]; exact X.pow_mem ha j) using 1
  funext y
  simp [φ, v, onCone, Polynomial.monomial_pow, mul_comm]

end Example

end RamanujanBound.Formal
