import Gln.GaussianModel.MaassForms.TwoLegs.Ideles.PrimeIdeles
import Gln.GaussianModel.MaassForms.TwoLegs.Ideles.FrobeniusDensity

noncomputable section
namespace Maass.Legs.Transfer
open GaussianFoundations GaussianFoundations.Integers Line Adelic Filter Topology AutomorphicFormDictionary
open Frobenius (mul_mem_group conj_mem_group real_mem_group isClopen_group)
open GaussianFoundations.Ideles (Place pnorm primeClass)
open scoped Classical
variable {ℓ M : ℕ} {F F' : Type} [Field F] [NumberField F] [Field F'] [NumberField F'] {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L}
  {Z : Flow} {N : Cover Θ Z} (A : Artin F N ℓ) {z w g : Z} {c : Cl F} {H : Subgroup Z}

def art (z : Z) : AutomorphicFormDictionary.Classes ℓ F := if h : ∃ c, (z, c) ∈ A.rel then toClasses ℓ h.choose else 1

theorem art_eq_toClasses (h : (z, c) ∈ A.rel) : art A z = toClasses ℓ c := by
  rw [art, dite_eq_left ⟨c, h⟩, ← div_eq_one, ← map_div, toClasses_eq_one]
  exact Frobenius.div_mem_units A (Exists.choose_spec (p := fun c => (z, c) ∈ A.rel) _) h

theorem mem_rel : (z, c) ∈ A.rel ↔ z ∈ A.group ∧ art A z = toClasses ℓ c := ⟨fun h => ⟨A.mem_group.2 ⟨c, h⟩, art_eq_toClasses A h⟩, fun ⟨m, e⟩ => by
  obtain ⟨d, h⟩ := A.mem_group.1 m
  rw [art_eq_toClasses A h, eq_comm, ← div_eq_one, ← map_div, toClasses_eq_one] at e
  simpa using mul_mem (A.ker.2 e) h⟩

theorem artinMap_mul_of_mem_group (h : z ∈ A.group) (k : w ∈ A.group) : art A (z * w) = art A z * art A w := by
  obtain ⟨c, h⟩ := A.mem_group.1 h
  obtain ⟨d, k⟩ := A.mem_group.1 k
  rw [art_eq_toClasses A h, art_eq_toClasses A k, art_eq_toClasses A (c := c * d) (mul_mem h k), map_mul]

theorem continuousAt_artinMap (h : z ∈ A.group) : ContinuousAt (art A) z := fun V n => by
  obtain ⟨c, h⟩ := A.mem_group.1 h
  exact (Frobenius.eventually_rel A (toClasses ℓ) (fun _ => toClasses_eq_one.2) h (art_eq_toClasses A h ▸ n)).mono fun w ⟨c, h, m⟩ => show _ ∈ V by rwa [art_eq_toClasses A h]

theorem artinMap_conj (m : z ∈ A.group) (h : g ∉ A.group) (k : w ∉ A.group) : art A (g * z * g⁻¹) = art A (w * z * w⁻¹) := by
  obtain ⟨c, r⟩ := A.mem_group.1 ((conj_mem_group A (g := w)).2 m)
  rw [art_eq_toClasses A r, ← art_eq_toClasses A (Frobenius.rel_conj A (g := g * w⁻¹) (by simp [mul_mem_group, h, k]) r)]; group

theorem exists_transfer : ∃ f : Z →ₜ* AutomorphicFormDictionary.Classes ℓ F,
    (∀ z ∈ A.group, ∀ g ∉ A.group, f z = art A z * art A (g * z * g⁻¹)) ∧ ∀ z ∉ A.group, f z = art A (z * z) := by
  obtain ⟨k, n⟩ := Frobenius.exists_flip A
  let f z := if z ∈ A.group then art A z * art A (k * z * k⁻¹) else art A (z * z)
  have a z (m : z ∈ A.group) g (h : g ∉ A.group) : f z = art A z * art A (g * z * g⁻¹) := by simp [f, m, artinMap_conj A m h n]
  have b z (m : z ∉ A.group) : f z = art A (z * z) := by simp [f, m]
  have sq z : z * z ∈ A.group := (mul_mem_group A).2 .rfl
  have conj {z} (m : z ∈ A.group) g := (conj_mem_group A (g := g)).2 m
  refine ⟨⟨.mk' f fun x y => ?_, continuous_iff_continuousAt.2 fun z => ?_⟩, a, b⟩
  · by_cases h : x ∈ A.group <;> by_cases l : y ∈ A.group
    · rw [a x h k n, a y l k n, a _ (mul_mem h l) k n, ← conj_mul, artinMap_mul_of_mem_group A h l, artinMap_mul_of_mem_group A (conj h k) (conj l k), mul_mul_mul_comm]
    · rw [a x h y l, b y l, b _ (by simp [mul_mem_group, h, l]), ← artinMap_mul_of_mem_group A h (conj h y), ← artinMap_mul_of_mem_group A (mul_mem h (conj h y)) (sq y)]; group
    · rw [b x h, a y l x h, b _ (by simp [mul_mem_group, h, l]), ← mul_assoc (art A _), ← artinMap_mul_of_mem_group A (sq x) l, mul_comm (art A _),
        ← artinMap_mul_of_mem_group A (conj l x) (mul_mem (sq x) l)]; group
    · have m : x * y ∈ A.group := by simp [mul_mem_group, h, l]
      have := artinMap_conj A (sq y) l h
      rw [← mul_assoc, mul_inv_cancel_right] at this
      rw [b x h, b y l, a _ m y l, this, ← artinMap_mul_of_mem_group A m (conj m y), mul_comm (art A _), ← artinMap_mul_of_mem_group A (conj (sq y) x) (sq x)]; group
  · by_cases h : z ∈ A.group
    · exact ((continuousAt_artinMap A h).mul ((continuousAt_artinMap A (conj h k)).comp (f := (k * · * k⁻¹)) (by fun_prop))).congr
        (eventually_of_mem ((isClopen_group A).isOpen.mem_nhds h) fun z m => (a z m k n).symm)
    · exact ((continuousAt_artinMap A (sq z)).comp (f := fun z => z * z) (by fun_prop)).congr
        (eventually_of_mem ((isClopen_group A).compl.isOpen.mem_nhds h) fun z m => (b z m).symm)

def ver : Z →ₜ* AutomorphicFormDictionary.Classes ℓ F := (exists_transfer A).choose

theorem transfer_eq_artin_mul_conj_of_mem (m : z ∈ A.group) (h : g ∉ A.group) : ver A z = art A z * art A (g * z * g⁻¹) := (exists_transfer A).choose_spec.1 z m g h
theorem transfer_eq_artin_sq_of_notMem (m : z ∉ A.group) : ver A z = art A (z * z) := (exists_transfer A).choose_spec.2 z m

theorem frob_cases (s : Settings Θ) (two : Module.finrank ℚ F = 2) (n : M ≠ 0) : ∀ᶠ p in atTop, ∀ z, Frob N p z → ∃ 𝔭 : Place F, ∃ u ∈ Ideles.U F M,
    (∃ 𝔮 ≠ 𝔭, pnorm 𝔭 = p ∧ pnorm 𝔮 = p ∧ ver A z = toClasses ℓ (primeClass 𝔭 * primeClass 𝔮 * u) ∧ ∃ u ∈ Ideles.U F M, (z, primeClass 𝔭 * u) ∈ A.rel) ∨
      z ∉ A.group ∧ pnorm 𝔭 = p ^ 2 ∧ ver A z = toClasses ℓ (primeClass 𝔭 * u) := by
  obtain ⟨κ, s⟩ := s N
  filter_upwards [s.unramified A n, Frobenius.eventually_above (A.frob n), Frobenius.eventually_splits two] with p dec frob cases z fr
  have P := fr.prime
  obtain ⟨H, dec, tame⟩ := dec P
  replace frob {𝔭 : Place F} {f : ℕ} (o : f = 1 ∨ f = 2) (e : pnorm 𝔭 = p ^ f) :
      (z ∈ A.group ↔ f = 1) ∧ ∃ g, ∃ u ∈ Ideles.U F M, ((g * z * g⁻¹) ^ f, primeClass 𝔭 * u) ∈ A.rel := by
    obtain ⟨q, k, v, e', fin, w, m, pos, iff, u, mu, r⟩ := frob 𝔭 (e ▸ Nat.le_self_pow (by omega) p)
    obtain rfl : p = q := (Nat.prime_dvd_prime_iff_eq P q.2).1 (P.dvd_of_dvd_pow (n := k) (e' ▸ e ▸ dvd_pow_self p (by omega)))
    obtain rfl : f = k := Nat.pow_right_injective P.two_le (e.symm.trans e')
    obtain ⟨g, i, k, rfl⟩ := Frobenius.exists_conj_pow (j := 1) (w := w) (fr.mem_classes dec) (by simpa using dec.periods v fin w m pos)
    obtain ⟨c, mc, a⟩ := tame i k
    obtain ⟨d, md, b⟩ := tame _ (Frobenius.conj_mem_classes k (g * z * g⁻¹))
    rw [pow_one] at r iff
    refine ⟨by rwa [A.group.mul_mem_cancel_right (A.mem_group.2 ⟨c, a⟩), conj_mem_group] at iff, g, ?_⟩
    obtain rfl | rfl := o
    · exact ⟨_, div_mem mu mc, by simpa [mul_div_assoc] using div_mem r a⟩
    · refine ⟨_, mul_mem (inv_mem md) (mul_mem mu (inv_mem mc)), ?_⟩
      convert mul_mem (inv_mem b) (mul_mem r (inv_mem a)) using 1
      exact Prod.ext (by simp [sq, mul_assoc]) (by simp [mul_assoc, mul_left_comm])
  obtain ⟨𝔭, 𝔮, ne, a, b⟩ | ⟨𝔭, a⟩ := cases P
  · obtain ⟨m, g, u, mu, r⟩ := frob (.inl rfl) (a.trans (pow_one p).symm)
    obtain ⟨-, g', u', mu', r'⟩ := frob (.inl rfl) (b.trans (pow_one p).symm)
    rw [pow_one] at r r'
    have out : g' * g⁻¹ ∉ A.group := fun m => one_ne_zero (Ideles.independent (N := 1) (m := 1) (n := 1) ne (by
      have := Frobenius.rel_conj A m r
      rw [show g' * g⁻¹ * (g * z * g⁻¹) * (g' * g⁻¹)⁻¹ = g' * z * g'⁻¹ by group] at this
      have := Frobenius.units_le (Frobenius.div_mem_units A this r')
      rwa [mul_div_mul_comm, Subgroup.mul_mem_cancel_right _ (Ideles.U_le (one_dvd M) (div_mem mu mu')), ← zpow_one (primeClass 𝔭),
        ← zpow_one (primeClass 𝔮)] at this)).1
    rw [mul_mem_group, inv_mem_iff] at out
    wlog h : g ∈ A.group generalizing 𝔭 𝔮 g g' u u'
    · exact this 𝔮 𝔭 ne.symm b a g' u' mu' r' g u mu r (by tauto) (by tauto)
    replace r : (z, primeClass 𝔭 * u) ∈ A.rel := by simpa [mul_assoc] using Frobenius.rel_conj A (inv_mem h) r
    refine ⟨𝔭, _, mul_mem mu mu', .inl ⟨𝔮, ne.symm, a, b, ?_, u, mu, r⟩⟩
    rw [transfer_eq_artin_mul_conj_of_mem A (g := g') (m.2 rfl) (by tauto), art_eq_toClasses A r, art_eq_toClasses A r', ← map_mul, mul_mul_mul_comm]
  · obtain ⟨m, g, u, mu, r⟩ := frob (.inr rfl) a
    refine ⟨𝔭, u, mu, .inr ⟨by simp [m], a, ?_⟩⟩
    rw [← art_eq_toClasses A r, sq, ← transfer_eq_artin_sq_of_notMem A (by simp [conj_mem_group, m])]; simp

variable (ℓ N H) in
def frobeniusFilter : Filter (Away ℓ × Z) := comap (·.1.1) atTop ⊓ 𝓟 {x | x.2 ∈ H ∧ Frob N x.1 x.2}

theorem eventually_frobs {P : Away ℓ × Z → Prop} : (∀ᶠ x in frobeniusFilter ℓ N H, P x) ↔ ∀ᶠ n in atTop, ∀ (p : Away ℓ) z, p.1 = n → z ∈ H → Frob N p z → P (p, z) := by
  simp only [frobeniusFilter, eventually_inf_principal, eventually_comap, Prod.forall, Set.mem_ofPred_eq, and_imp]

variable [Fact ℓ.Prime] {E E' : Type} [NormedField E] [NormedField E'] {Q : Quadratic ℓ E} {Q' : Quadratic ℓ E'} (D : AutomorphicFormDictionary Q F) (s : Settings Θ)
include s

theorem tendsto_transfer_div_ofPrime : Tendsto (fun x => ver A x.2 / D.ofPrime x.1) (frobeniusFilter ℓ N H) (𝓝 1) := fun W w => by
  obtain ⟨V, v, l⟩ := exists_nhds_one_split ((map_continuous (toClasses ℓ)).tendsto' 1 1 (map_one _) w)
  obtain ⟨M, n, sub⟩ := Ideles.exists_U_subset v
  refine eventually_frobs.2 ?_
  filter_upwards [frob_cases A s D.finrank n, eventually_unitsAt v]
  rintro _ cases small p z rfl - fr
  obtain ⟨x, h, u, m, e⟩ : ∃ x : Ideles.Idele F, Spans p x ∧ ∃ u ∈ Ideles.U F M, ver A z = toClasses ℓ (x * u : Cl F) := by
    obtain ⟨𝔭, u, m, ⟨𝔮, ne, a, b, e, -⟩ | ⟨-, a, e⟩⟩ := cases z fr
    exacts [⟨_, D.spans_split ne.symm a b, u, m, e⟩, ⟨_, D.spans_inert a, u, m, e⟩]
  obtain ⟨u', m', e'⟩ := h.class_eq D
  simpa [e, e', mul_assoc] using l _ (small p.2.1 m') _ (sub m)

theorem tendsto_norm {f : AutomorphicFormDictionary.Classes ℓ F →ₜ* AutomorphicFormDictionary.Classes ℓ F} (h : ∀ t, f (D.inverseIdeleClass t) = D.ofScalar t.1.det) :
    Tendsto (fun x => f (art A x.2) / D.ofPrime x.1) (frobeniusFilter ℓ N A.group) (𝓝 1) := fun W w => by
  obtain ⟨V, v, l⟩ := exists_nhds_one_split w
  obtain ⟨M, n, sub⟩ := Ideles.exists_U_subset ((map_continuous (f.comp (toClasses ℓ))).tendsto' 1 1 (map_one _) v)
  refine eventually_frobs.2 ?_
  filter_upwards [frob_cases A s D.finrank n, eventually_unitsAt ((map_continuous (toClasses ℓ)).tendsto' 1 1 (map_one _) v)]
  rintro _ cases small p z rfl mem fr
  obtain ⟨𝔭, _, -, ⟨_, -, a, -, -, u, m, r⟩ | ⟨n, -⟩⟩ := cases z fr
  · obtain ⟨u', m', e⟩ := D.norm_prime h a
    simpa [art_eq_toClasses A r, e, mul_assoc] using l _ (small p.2.1 m') _ (sub m)
  · contradiction

variable [Integers.Large L]

omit [Fact ℓ.Prime] in
theorem eq_one {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] (f : Z → G) (mul : ∀ a b, f (a * b) = f a * f b)
    (c : Continuous f) (h : Tendsto (fun x => f x.2) (frobeniusFilter ℓ N ⊤) (𝓝 1)) (z) : f z = 1 :=
  eq_one_of_frob N s (H := ⊤) isOpen_univ (fun _ => trivial) (fun a _ b _ => mul a b) (fun _ _ => c.continuousAt) (fun V v => by
    filter_upwards [eventually_frobs.1 (h v), eventually_ne_atTop ℓ] with p h n z m fr using h ⟨p, fr.prime, n⟩ z rfl m fr) trivial

omit [Fact ℓ.Prime] in
theorem exists_factor {G U : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [Group U] [TopologicalSpace U] {i : U →ₜ* G}
    (emb : IsClosedEmbedding i) (f g : Z →ₜ* G) (u : Away ℓ → U) (h : Tendsto (fun x => f x.2 / (g x.2 * i (u x.1))) (frobeniusFilter ℓ N ⊤) (𝓝 1)) :
    ∃ χ : Z →ₜ* U, ∀ z, f z = g z * i (χ z) := by
  let K := i.toMonoidHom.range
  have : IsClosed (K : Set G) := emb.isClosed_range
  have mul a b : f (a * b) / g (a * b) = f a / g a * (f b / g b) := by simp only [map_mul, mul_div_mul_comm]
  have c : Continuous fun z => f z / g z := by fun_prop
  have (z : Z) : ∃ u, i u = f z / g z := (QuotientGroup.eq_one_iff (N := K) _).1 <|
    eq_one (ℓ := ℓ) (N := N) s (fun z => ((f z / g z : G) : G ⧸ K)) (fun a b => congrArg _ (mul a b)) (QuotientGroup.continuous_mk.comp c)
      (((QuotientGroup.continuous_mk.tendsto 1).comp h).congr fun x => by
        rw [Function.comp_apply, ← div_div, div_eq_mul_inv]
        exact QuotientGroup.mk_mul_of_mem _ (K.inv_mem ⟨_, rfl⟩)) z
  choose χ e using this
  exact ⟨⟨.mk' χ fun a b => emb.injective (by rw [map_mul, e, e, e, mul]), emb.continuous_iff.2 (c.congr fun z => (e z).symm)⟩,
    fun z => div_eq_iff_eq_mul'.1 (e z).symm⟩

theorem transfer_eq_norm {t} (m : z ∈ A.group) (e : art A z = D.inverseIdeleClass t) : ver A z = D.ofScalar t.1.det := by
  obtain ⟨f, h⟩ := D.exists_norm
  have := (tendsto_transfer_div_ofPrime A D s).div' (tendsto_norm A D s h)
  simp only [div_div_div_cancel_right, div_one] at this
  rw [← h, ← e, ← div_eq_one]
  refine eq_one_of_frob N s (f := fun z => ver A z / f (art A z)) (isClopen_group A).isOpen (real_mem_group A)
    (fun a h b k => by simp only [artinMap_mul_of_mem_group A h k, map_mul, mul_div_mul_comm])
    (fun a h => (map_continuousAt ..).div' ((map_continuousAt f _).comp (continuousAt_artinMap A h))) (fun V v => ?_) m
  filter_upwards [eventually_frobs.1 (this v), eventually_ne_atTop ℓ] with p h n z m fr using h ⟨p, fr.prime, n⟩ z rfl m fr

def Gives (χ : Z →ₜ* unitGroup ℓ) : Prop := ∀ z, ver A z = D.ofScalar (ofPos ℓ Z z * ofUnit ℓ (χ z))

theorem exists_gives : ∃ χ, Gives A D χ := by
  refine (exists_factor (N := N) s D.isClosedEmbedding_ofUnit (ver A) (D.ofScalar.comp (ofPos ℓ Z)) primeUnit
    ((tendsto_transfer_div_ofPrime A D s).congr' (eventually_frobs.2 (.of_forall fun _ p z _ _ fr => ?_)))).imp fun χ h z => ?_
  · simp [ofPrime, ofPos_apply, fr.pos]
  · simp [h z]

variable {A D} {χ ψ : Z →ₜ* unitGroup ℓ}

omit [Integers.Large L] in
theorem Gives.tendsto (h : Gives A D χ) : Tendsto (fun x => χ x.2 / primeUnit x.1) (frobeniusFilter ℓ N ⊤) (𝓝 1) := by
  rw [D.isClosedEmbedding_ofUnit.tendsto_nhds_iff, map_one]
  exact (tendsto_transfer_div_ofPrime A D s).congr' (eventually_frobs.2 (.of_forall fun _ p z _ _ fr => by simp [h z, ofPrime, ofPos_apply, fr.pos]))

theorem Gives.eq {A' : Artin F' N ℓ} {D' : AutomorphicFormDictionary Q' F'} (h : Gives A D χ) (k : Gives A' D' ψ) : χ = ψ :=
  ContinuousMonoidHom.ext fun z => div_eq_one.1 <| eq_one (ℓ := ℓ) (N := N) s (fun z => χ z / ψ z) (by simp only [map_mul, mul_div_mul_comm, implies_true])
    (by fun_prop) (by simpa only [div_div_div_cancel_right, div_one] using (h.tendsto s).div' (k.tendsto s)) z

end Maass.Legs.Transfer
