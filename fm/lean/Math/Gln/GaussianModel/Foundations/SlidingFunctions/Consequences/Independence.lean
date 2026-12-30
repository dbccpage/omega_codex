import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.Cancellation
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.MatrixCoefficients

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Filter Matrix Systems
open scoped Classical
variable {G : Type} [Group G] {ℓ ℓ' r r' : ℕ} [Fact ℓ.Prime] [Fact ℓ'.Prime] {ι : ℚ_[ℓ] →+* ℂ} {ι' : ℚ_[ℓ'] →+* ℂ} {f f' u : GalQ → ℂ}

open Polynomial in
theorem trace_zpow {ρ : G →* Matrix (Fin r) (Fin r) ℂ} {ρ' : G →* Matrix (Fin r') (Fin r') ℂ} {g} (h : ∀ j : ℕ, (ρ (g ^ j)).trace = (ρ' (g ^ j)).trace) (j : ℤ) :
    (ρ (g ^ j)).trace = (ρ' (g ^ j)).trace := by
  let P := (ρ g).charpoly * (ρ' g).charpoly
  have ne {r} (ρ : G →* Matrix (Fin r) (Fin r) ℂ) : (ρ g).charpoly.coeff 0 ≠ 0 :=
    right_ne_zero_of_mul ((det_eq_sign_charpoly_coeff (ρ g)).symm.trans_ne ((Group.isUnit g).map (detMonoidHom.comp ρ)).ne_zero)
  have sum {r} (ρ : G →* Matrix (Fin r) (Fin r) ℂ) (h : aeval (ρ g) P = 0) (j : ℤ) : ∑ i ∈ .range (P.natDegree + 1), P.coeff i * (ρ (g ^ (j + i))).trace = 0 := by
    simpa [aeval_eq_sum_range, Finset.mul_sum, _root_.zpow_add] using congr((ρ (g ^ j) * $h).trace)
  induction n : (-j).toNat using Nat.strong_induction_on generalizing j with | _ m ih
  obtain l | l := le_or_gt 0 j
  · lift j to ℕ using l; simpa only [zpow_natCast] using h j
  have := (sum ρ (by simp [P, aeval_self_charpoly]) j).trans (sum ρ' (by simp [P, aeval_self_charpoly]) j).symm
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_congr rfl fun i _ => by rw [ih _ (by omega) _ rfl]] at this
  simpa [P, ne] using this

variable [Calculus]

theorem cycloPow_add (i j : ℤ) (f : GalQ → ℂ) : ⇑(cycloPow ι (i + j)) * f = cycloPow ι i * (cycloPow ι j * f) := by ext; simp [zpow_add₀ cyclo_ne_zero, mul_assoc]

theorem cycloPow_zero : ⇑(cycloPow ι 0) = 1 := by ext; simp

variable (ι) in
def twisted : Subsemiring (GalQ → ℂ) where
  carrier := {f | ∃ j : ℕ, IsSystem ι ⊤ (cycloPow ι j * f)}
  zero_mem' := ⟨0, by simpa using Operations.zero (H := ⊤) isOpen_univ⟩
  one_mem' := ⟨0, IsSystem.twist Operations.one 0⟩
  add_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by convert (a.twist j).add (b.twist i) using 1; rw [Nat.cast_add, cycloPow_add]; ring⟩
  mul_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by convert a.mul b using 1; rw [Nat.cast_add, cycloPow_add]; ring⟩

theorem exists_of_twisted : f ∈ twisted ι → ∃ j g, IsSystem ι ⊤ g ∧ f = cycloPow ι j * g :=
  fun ⟨j, h⟩ => ⟨-j, _, h, by simp [← cycloPow_add, cycloPow_zero]⟩

variable (ι) in
def entries : Subalgebra ℂ (GalQ → ℂ) := coefs (twisted ι) fun _ h => let ⟨_, _, s, e⟩ := exists_of_twisted h; e ▸ s.isChar.twist _

theorem twist_mem (h : IsMotive ι ⊤ u) (j) : cycloPow ι j * u ∈ entries ι := by
  obtain ⟨f, s, m⟩ := h
  obtain ⟨n, e⟩ : ∃ n : ℕ, j.natAbs + j = n := Int.eq_ofNat_of_zero_le (by omega)
  exact mul_mem ⟨_, ⟨j.natAbs, by simpa only [← e, cycloPow_add, mul_one (⇑(cycloPow ι j))] using IsSystem.twist (ι := ι) Operations.one n⟩, self_mem_translates⟩
    ⟨f, ⟨0, s.twist 0⟩, s.isChar.mem_translates m⟩

theorem exists_motive (c : IsChar ⊤ f) (h : f ∈ entries ι) (m : u ∈ pieces ⊤ f) : ∃ j v, IsMotive ι ⊤ v ∧ u = cycloPow ι j * v := by
  obtain ⟨_, t, m⟩ := (mem_coefs c).1 h u m
  obtain ⟨j, g, s, rfl⟩ := exists_of_twisted t
  obtain ⟨v, i, rfl⟩ := Multiset.mem_map.1 (s.isChar.pieces_twist _ ▸ m)
  exact ⟨j, v, ⟨g, s, i⟩, rfl⟩

variable [Weights]

theorem isMotive_dual {H w} (h : IsMotive ι H u) (pure : OfWeight u w) : IsMotive ι H (cycloPow ι w * dual u) :=
  h.imp fun _ m => ⟨m.1, mul_comm (dual u) _ ▸ mult_pos.1 ((mult_pos.2 m.2).trans_eq (PureMotives.mult_dual m.1 m.2 pure).symm)⟩

theorem dual_mem_entries : f ∈ entries ι → dual f ∈ entries ι := dual_mem_coefs fun f t => by
  have c : IsChar ⊤ f := let ⟨_, _, s, e⟩ := exists_of_twisted t; e ▸ s.isChar.twist _
  rw [← c.dual.sum_pieces, c.pieces_dual]
  refine multiset_sum_mem _ (Multiset.forall_mem_map_iff.2 fun u m => ?_)
  obtain ⟨j, v, h, rfl⟩ := exists_motive c ⟨f, t, self_mem_translates⟩ m
  obtain ⟨w, -, pure⟩ := PureMotives.exists_weight h
  have := twist_mem (isMotive_dual h pure) (-j - w)
  rwa [← cycloPow_add, sub_add_cancel, show ⇑(cycloPow ι (-j)) = dual (cycloPow ι j) by ext; rw [dual, map_inv]; simp] at this

theorem power_mem (S : System ⊥ ℓ) (j : ℤ) : (fun σ => S.char ι (σ ^ j)) ∈ entries ι := by
  let ρ : GalQ →* _ := (S.hom ι).comp ((MonoidHom.id _).codRestrict _ mem_rational)
  have one (a b) : (ρ · a b) ∈ entries ι := by
    obtain ⟨x, m, e⟩ := entry_mem (ρ := S.hom ι) (Links.semisimple_map ι) a b
    exact ⟨S.char ι, ⟨0, IsSystem.twist (by simpa using S.isSystem ι) 0⟩, funext (fun σ => e ⟨σ, mem_rational σ⟩) ▸ S.char_hom ι ▸ translates_mono le_top m⟩
  have all (n : ℕ) (a b) : (fun σ => ρ (σ ^ n) a b) ∈ entries ι := by
    induction n generalizing b with
    | zero => exact (entries ι).algebraMap_mem (ρ 1 a b)
    | succ n ih => simpa only [pow_succ, map_mul, mul_apply, Finset.sum_fn, Pi.mul_apply] using sum_mem (t := .univ) fun c _ => mul_mem (ih c) (one c b)
  have (n : ℕ) : (fun σ => S.char ι (σ ^ n)) ∈ entries ι := by
    convert sum_mem (t := .univ) fun a _ => all n a a
    rw [← S.char_hom, char_of_mem _ (mem_rational _), Finset.sum_apply]; rfl
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · simpa using this n
  · convert dual_mem_entries (this n); simp [dual]

variable [TopologicalSpace G] [IsTopologicalGroup G] (𝒢 : Lift G)

def Lift.image (u : GalQ → ℂ) : ℤ × C(G, ℂ) := Classical.epsilon fun y => 𝒢.Gives ⊤ u y.1 y.2 ∧ IsIrr ⊤ y.2

theorem image_spec [𝒢.Carries ι] (c : IsChar ⊤ f) (h : f ∈ entries ι) (m : u ∈ pieces ⊤ f) : 𝒢.Gives ⊤ u (𝒢.image u).1 (𝒢.image u).2 ∧ IsIrr ⊤ (𝒢.image u).2 := by
  obtain ⟨j, v, mot, rfl⟩ := exists_motive c h m
  obtain ⟨w, φ, g, i, -⟩ := 𝒢.exists_gives mot
  exact Classical.epsilon_spec (p := fun y : ℤ × C(G, ℂ) => 𝒢.Gives ⊤ _ y.1 y.2 ∧ IsIrr ⊤ y.2) ⟨(_, ⟨φ, g.2⟩), g.twist ι j, i⟩

theorem eq_sum_image [𝒢.Carries ι] (c : IsChar ⊤ f) (h : f ∈ entries ι) :
    ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, ∀ j : ℕ, f (𝒢.galois x.2 ^ j) = (((pieces ⊤ f).map 𝒢.image).map fun y => (radius x.1 y.1 : ℂ) ^ j * y.2 (x.2 ^ j)).sum :=
  ((eventually_all_finset (parts ⊤ f)).2 fun _ m => (image_spec 𝒢 c h (mem_parts.1 m)).1.eq).mono fun x e j => by
    rw [← congrFun c.sum_pieces, Pi.multiset_sum_apply, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun u m => e u (mem_parts.2 m) j)

variable [𝒢.IsDense]

theorem images_eq [𝒢.Carries ι] [𝒢.Carries ι'] (c : IsChar ⊤ f) (c' : IsChar ⊤ f') (h : f ∈ entries ι) (h' : f' ∈ entries ι')
    (e : ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, f (𝒢.galois x.2) = f' (𝒢.galois x.2)) : (pieces ⊤ f).map 𝒢.image = (pieces ⊤ f').map 𝒢.image := by
  let Φ (s : Multiset (ℤ × C(G, ℂ))) := (s.map fun y => Finsupp.single y.1 y.2).sum
  have count (s) (i : ∀ y ∈ s, IsIrr ⊤ ⇑(Prod.snd y : C(G, ℂ))) (y : ℤ × C(G, ℂ)) : IsChar ⊤ ⇑(Φ s y.1) ∧ mult ⊤ (Φ s y.1) y.2 = s.count y := by
    induction s using Multiset.induction with
    | empty => exact ⟨.zero, by simp [Φ, mult]⟩
    | cons z s ih =>
      obtain ⟨i, rest⟩ := Multiset.forall_mem_cons.1 i
      obtain ⟨c, e⟩ := ih rest
      rw [show Φ (z ::ₘ s) = .single z.1 z.2 + Φ s by simp [Φ]]
      by_cases same : y.1 = z.1
      · simp [← same, i.isChar.add c, i.isChar.mult_add c, i.mult_eq, e, Multiset.count_cons, Prod.ext_iff, add_comm (ite ..)]
      · simp [same, c, e, Prod.ext_iff]
  have : Φ ((pieces ⊤ f).map 𝒢.image) = Φ ((pieces ⊤ f').map 𝒢.image) := 𝒢.graded_injective <| by
    filter_upwards [e, eq_sum_image 𝒢 c h, eq_sum_image 𝒢 c' h'] with x e a b
    simpa [Φ, map_multiset_sum] using (a 1).symm.trans (Eq.trans (by rwa [pow_one]) (b 1))
  ext y
  rw [← (count _ (Multiset.forall_mem_map_iff.2 fun _ m => (image_spec 𝒢 c h m).2) y).2, this,
    (count _ (Multiset.forall_mem_map_iff.2 fun _ m => (image_spec 𝒢 c' h' m).2) y).2]

theorem occurrences_cyclo [𝒢.Carries ι] (c : IsChar ⊤ f) (h : f ∈ entries ι) (j : ℤ) : occurrences f {cyclo ι ^ j} = ((pieces ⊤ f).map 𝒢.image).count (2 * j, 1) := by
  rw [occurrences_single c, mult, Multiset.count_map, Multiset.count_eq_card_filter_eq]
  refine congrArg _ (Multiset.filter_congr fun u m => ?_)
  have g := (image_spec 𝒢 c h m).1
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨a, b⟩ := (𝒢.gives_cyclo ι j).unique (cast (congrArg (𝒢.Gives ⊤ · _ _) e.symm) g)
    exact Prod.ext (b one_ne_zero) (DFunLike.coe_injective a)
  obtain ⟨i, v, mot, rfl⟩ := exists_motive c h m
  obtain ⟨w, φ, k, -⟩ := 𝒢.exists_gives mot
  rw [← e] at g
  obtain ⟨n, rfl⟩ := ((Lift.Gives.unit 𝒢 (H := ⊤) isOpen_univ).eq_iff k (.unit isOpen_univ) mot).1 (by simpa using (g.unique (k.twist ι i)).1)
  rw [← cycloPow_add, unit_top, mul_one] at g ⊢
  exact congrArg (cyclo ι ^ ·) (mul_left_cancel₀ two_ne_zero ((g.unique (𝒢.gives_cyclo ι _)).2 one_ne_zero))

include 𝒢 in
theorem independenceOfL [∀ ℓ [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ), 𝒢.Carries ι] : IndependenceOfEll := by
  intro ℓ ℓ' r r' _ _ ρ ρ' θ θ' h h' e ι ι'
  have tr {ℓ r} [Fact (Nat.Prime ℓ)] (ι : ℚ_[ℓ] →+* ℂ) (ρ : GalQ →* Matrix (Fin r) (Fin r) ℚ_[ℓ]) (σ) :
    ((ι.mapMatrix.toMonoidHom.comp ρ) σ).trace = ι (ρ σ).trace := (AddMonoidHom.map_trace ι _).symm
  have c {ℓ r} [Fact (Nat.Prime ℓ)] (ι : ℚ_[ℓ] →+* ℂ) (ρ : GalQ →* Matrix (Fin r) (Fin r) ℚ_[ℓ]) : IsChar ⊤ fun σ => ι (ρ σ).trace :=
    funext (tr ι ρ) ▸ isChar_trace _
  have along {ℓ r} [Fact (Nat.Prime ℓ)] (ι : ℚ_[ℓ] →+* ℂ) (ρ : GalQ → Matrix (Fin r) (Fin r) ℚ_[ℓ]) (P σ) :
    ι (tensorTrace P ρ σ) = P.aeval fun j : ℤ => ι (ρ (σ ^ j)).trace := MvPolynomial.comp_aeval_apply _ ι.toRatAlgHom P
  have mem {ℓ r θ} [Fact (Nat.Prime ℓ)] (ι : ℚ_[ℓ] →+* ℂ) {ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]} (h : HasExponent ρ θ) (P) :
      (fun σ => ι (tensorTrace P ρ σ)) ∈ entries ι := by
    obtain ⟨S, e, -⟩ := h.exists_system
    simp only [along, ← e]
    induction P using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.aeval_C]; exact (entries ι).algebraMap_mem _
    | add P Q a b => simp only [map_add]; exact add_mem a b
    | mul_X P j a => simp only [map_mul, MvPolynomial.aeval_X]; exact mul_mem a (power_mem S j)
  have m : (fun σ => ι (ρ σ).trace) ∈ entries ι := by simpa [tensorTrace] using mem ι h (.X 1)
  have m' : (fun σ => ι' (ρ' σ).trace) ∈ entries ι' := by simpa [tensorTrace] using mem ι' h' (.X 1)
  have same := images_eq 𝒢 (c ι ρ.1) (c ι' ρ'.1) m m' <| by
    filter_upwards [𝒢.large e, 𝒢.large h.unramified, 𝒢.large h'.unramified] with x ⟨_, e, σ, f, i⟩ u u'
    obtain ⟨a, e, e'⟩ := e σ f
    rw [ρ.1.eq_iff.2 (Motives.map_inertia ρ u.2.1 i), ρ'.1.eq_iff.2 (Motives.map_inertia ρ' u'.2.1 i)]
    simp [e, e']
  have powers : ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, ∀ j : ℤ, ι (ρ (𝒢.galois x.2 ^ j)).trace = ι' (ρ' (𝒢.galois x.2 ^ j)).trace := by
    filter_upwards [eq_sum_image 𝒢 (c ι ρ.1) m, eq_sum_image 𝒢 (c ι' ρ'.1) m'] with x a b j
    exact (tr ι ρ.1 _).symm.trans ((trace_zpow (fun j => by rw [tr, tr, a, b, same]) j).trans (tr ι' ρ'.1 _))
  have key {f f'} (c : IsChar ⊤ f) (c' : IsChar ⊤ f') (P) (e : ∀ σ, f σ = ι (tensorTrace P ρ σ)) (e' : ∀ σ, f' σ = ι' (tensorTrace P ρ' σ)) (j : ℤ) :
      occurrences f {cyclo ι ^ j} = occurrences f' {cyclo ι' ^ j} := by
    obtain rfl := funext e; obtain rfl := funext e'
    rw [occurrences_cyclo 𝒢 c (mem ι h P), occurrences_cyclo 𝒢 c' (mem ι' h' P),
      images_eq 𝒢 c c' (mem ι h P) (mem ι' h' P) (powers.mono fun x e => by simp only [along, e])]
  refine ⟨fun a b => ?_, fun W W' P j e e' => key (c ι W) (c ι' W') P (by simp [e]) (by simp [e']) j, fun i => ?_⟩
  · have pow {f : GalQ → ℂ} (c : IsChar ⊤ f) (a : ℕ) : IsChar ⊤ (f ^ a) := by
      cases a; exacts [by simpa using isChar_unit (H := (⊤ : Subgroup GalQ)) (K := ℂ), c.pow (Nat.succ_ne_zero _)]
    exact key ((pow (c ι ρ.1) a).mul (pow (c ι ρ.1).dual b) |> cast (by congr; ext; simp [dual]))
      ((pow (c ι' ρ'.1) a).mul (pow (c ι' ρ'.1).dual b) |> cast (by congr; ext; simp [dual])) (.X 1 ^ a * .X (-1) ^ b) (by simp [tensorTrace]) (by simp [tensorTrace])
  have one := congrArg Multiset.card same
  rw [Multiset.card_map, Multiset.card_map, ← funext (tr ι ρ.1), (isIrr_trace (ρ := ι.mapMatrix.toMonoidHom.comp ρ.1) i).pieces_eq] at one
  obtain ⟨u, e⟩ := Multiset.card_eq_one.1 one.symm
  refine irreducible_of_isIrr (ρ := ι'.mapMatrix.toMonoidHom.comp ρ'.1) ?_
  rw [funext (tr ι' ρ'.1), ← (c ι' ρ'.1).sum_pieces, e, Multiset.sum_singleton]
  exact isIrr_of_mem (e ▸ Multiset.mem_singleton_self u)

end GaussianFoundations.SlidingFunctions.Consequences
