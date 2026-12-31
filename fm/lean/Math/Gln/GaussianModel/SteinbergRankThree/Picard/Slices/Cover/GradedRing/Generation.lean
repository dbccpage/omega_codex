import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.GradedPolynomialRing

namespace SteinbergRankThree.Picard.Slices
open Finset MvPolynomial
open Filter hiding map

theorem IsForm.mem_of_monomials {ι : Type} {k : ι → ℕ} {f} (h : IsForm k f) (G : AddSubgroup (MvPolynomial (ι × Fin 2) ℤ))
    (m : ∀ ν, pencilDegree ν = k → monomial ν 1 ∈ G) : f ∈ G := by
  rw [f.as_sum]
  exact sum_mem fun ν s => by simpa only [smul_monomial, smul_eq_mul, mul_one] using G.zsmul_mem (m ν (h ν s)) (f.coeff ν)

namespace Nets.Cover

variable {κ S : Type} [DecidableEq κ] [CommRing S] {N : Nets κ S} (X : N.Cover) {j : κ} {μ : X.ι × Fin 2 →₀ ℕ} {k : X.ι → ℕ} {m : κ → ℕ} {s : S}

theorem mem_of_z_mul (l : ∀ i, X.π i = j → X.ρ i < pencilDegree μ i) (G : AddSubgroup (MvPolynomial (X.ι × Fin 2) ℤ))
    (h : ∀ c, X.line c = j → ∀ ν, Pi.single j 1 ∘ X.π + pencilDegree ν = pencilDegree μ → X.z c * monomial ν 1 ∈ G) : monomial μ 1 ∈ G := by
  obtain ⟨ev, e⟩ : ∃ ev : MvPolynomial (X.ι × Fin 2) ℤ →+* MvPolynomial (X.ι × Fin 2) ℤ,
      ∀ ν, ev (monomial ν 1) = monomial (ν.filter (X.π ·.1 = j)) 1 :=
    ⟨AddMonoidAlgebra.mapDomainRingHom ℤ (Finsupp.filterAddHom (X.π ·.1 = j)), fun ν => AddMonoidAlgebra.mapDomain_single⟩
  obtain ⟨ν, d, o⟩ : ∃ ν, pencilDegree ν = X.ρ + (0 : κ → ℕ) ∘ X.π + Pi.single j 1 ∘ X.π ∧ ν.filter (X.π ·.1 = j) ≤ μ := by
    let t (i) := X.ρ i + if X.π i = j then 1 else 0
    refine ⟨Finsupp.equivFunOnFinite.symm fun v => if v.2 = 0 then min (t v.1) (μ (v.1, 0)) else t v.1 - μ (v.1, 0), funext fun i => ?_, fun ⟨i, c⟩ => ?_⟩
    · simp [pencilDegree, Pi.single_apply, t]; omega
    · by_cases q : X.π i = j
      · have := l i q
        fin_cases c <;> simp [pencilDegree, t, q] at this ⊢; omega
      · simp [q]
  obtain ⟨α, rfl⟩ := exists_add_of_le o
  obtain ⟨t, f, q⟩ := X.spans (f := monomial ν 1) fun _ s => mem_singleton.1 (support_monomial_subset s) ▸ d
  rw [← mul_one 1, ← monomial_mul_monomial, ← e, q, map_sum, sum_mul]
  refine sum_mem fun c s => ?_
  have s := (mem_filter.1 s).2
  have z : ev (X.z c) = X.z c := (X.z_form c).mem_of_monomials (ev.toAddMonoidHom.eqLocus (.id _)) fun β b => (e β).trans <| by
    refine congrArg (monomial · 1) ((Finsupp.filter_eq_self_iff ..).2 fun ⟨i, c⟩ n => by_contra fun u => n ?_)
    have := congrFun b i
    simp [pencilDegree, s, show X.π i ≠ j from u] at this
    fin_cases c <;> simp [this]
  rw [map_mul, z]
  refine (f c).mem_of_monomials (G.comap ((AddMonoidHom.mulRight (monomial α 1)).comp ((AddMonoidHom.mulLeft (X.z c)).comp ev.toAddMonoidHom)))
    fun β b => ?_
  show X.z c * ev _ * _ ∈ G
  rw [e, mul_assoc, monomial_mul_monomial, mul_one]
  refine h c s _ (funext fun i => ?_)
  have b := congrFun b i
  have d := congrFun d i
  by_cases u : X.π i = j <;> simp [pencilDegree, u] at b d ⊢; omega

def Solves (k : X.ι → ℕ) (G : AddSubgroup (MvPolynomial (X.ι × Fin 2) S)) : Prop := ∀ c e, X.d c + e = k → ∀ t ∈ X.sec e, X.w c * t ∈ G

variable {X} {G : AddSubgroup (MvPolynomial (X.ι × Fin 2) S)}

theorem Solves.mem_iff (h : X.Solves k G) (c) (e : X.d c + (m ∘ X.π + pencilDegree μ) = k) (t : s ∈ N.sec m) :
    monomial μ (X.y c * s) ∈ G ↔ (X.z c).map (Int.castRingHom S) * monomial μ s ∈ G := by
  rw [← G.add_mem_cancel_left (h c _ e _ (X.monomial_mem rfl t)) (y := _ * _), w, ← add_mul, sub_add_cancel, C_mul_monomial]

theorem Solves.reduce (h : X.Solves k G) (e : m ∘ X.π + pencilDegree μ = k) (t : s ∈ N.sec m) (l : ∀ i, X.π i = j → X.ρ i < pencilDegree μ i)
    (g : ∀ c ν, Pi.single j 1 ∘ X.π + pencilDegree ν = pencilDegree μ → monomial ν (N.x j c * s) ∈ G) : monomial μ s ∈ G := by
  have q (ν : X.ι × Fin 2 →₀ ℕ) : map (Int.castRingHom S) (monomial ν 1) * C s = monomial ν s := by
    rw [mul_comm, map_monomial, C_mul_monomial, map_one, mul_one]
  rw [← q]
  refine X.mem_of_z_mul l (G.comap ((AddMonoidHom.mulRight (C s)).comp (map (Int.castRingHom S)).toAddMonoidHom)) fun c u ν d => ?_
  show map (Int.castRingHom S) (X.z c * _) * C s ∈ G
  have v : X.d c + (m ∘ X.π + pencilDegree ν) = k := by rw [← e, ← d, Cover.d, u, add_left_comm]
  rw [map_mul, mul_assoc, q, ← h.mem_iff c v t]
  obtain z | ⟨i, c, rfl⟩ := X.y_cases c
  · simp [z]
  · obtain rfl := (X.line_place i c).symm.trans u
    rw [X.y_place]; exact g c ν d

variable (X) in
theorem sec_le_of_solves [Finite κ] : ∀ᶠ a in atTop, ∀ i G, X.Solves (a + Pi.single i 1) G → (∀ c, ∀ t ∈ X.sec a, X.pencil i c * t ∈ G) →
    (∀ r ∈ X.sec (a + Pi.single i 1), C N.ϖ * r ∈ G) → X.sec (a + Pi.single i 1) ≤ G := by
  obtain ⟨M, gen⟩ := eventually_atTop.1 N.generates
  filter_upwards [eventually_ge_atTop (X.ρ + M ∘ X.π)] with a l i G h p v
  have easy {m μ s} (e : m ∘ X.π + pencilDegree μ = a + Pi.single i 1) (t : s ∈ N.sec m) (o : pencilDegree μ i ≠ 0) : monomial μ s ∈ G := by
    obtain ⟨c, o⟩ : ∃ c, 1 ≤ μ (i, c) := by rw [Fin.exists_fin_two]; unfold pencilDegree at o; omega
    obtain ⟨ν, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.2 o)
    rw [monomial_single_add, pow_one]
    rw [pencilDegree_add, pencilDegree_single, add_comm _ (pencilDegree ν), ← add_assoc] at e
    exact p c _ (X.monomial_mem (add_right_cancel e) t)
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨m, μ, e, s, t, rfl⟩
  induction q : M - m using WellFoundedLT.induction generalizing m μ s with | _ n ind => ?_
  subst q
  have big (i') : X.ρ i' + M (X.π i') + (Pi.single i 1 : X.ι → ℕ) i' ≤ m (X.π i') + pencilDegree μ i' :=
    (Nat.add_le_add_right (l i') _).trans (congrFun e i').ge
  by_cases! o : ∃ j, m j < M j
  · obtain ⟨j, o⟩ := o
    refine h.reduce (j := j) e t (by rintro i' rfl; have := big i'; omega) fun c ν d =>
      ind _ ?_ (Pi.single j 1 + m) ν (by rw [← e, ← d, add_left_comm, ← add_assoc]; rfl) _ (N.mul_mem (N.x_mem j c) t) rfl
    exact Pi.lt_def.2 ⟨fun j => by simp only [Pi.sub_apply, Pi.add_apply]; omega, j, by simp; omega⟩
  by_cases! z : pencilDegree μ i ≠ 0
  · exact easy e t z
  obtain ⟨m, large, rfl⟩ : ∃ m' ≥ M, m = m' + Pi.single (X.π i) 1 := by
    have := big i
    rw [z, Pi.single_eq_same] at this
    refine ⟨m - Pi.single (X.π i) 1, fun j => ?_, funext fun j => ?_⟩ <;> by_cases q : j = X.π i <;> simp [q, o] <;> omega
  obtain ⟨y, u, r, k, rfl⟩ := gen m large _ s t
  rw [map_add, map_sum, ← C_mul_monomial]
  refine G.add_mem (sum_mem fun c _ => ?_) (v _ (X.monomial_mem e k))
  have d : X.d (X.place _ c) + (m ∘ X.π + pencilDegree μ) = a + Pi.single i 1 := by rw [← e, d, line_place, add_left_comm, ← add_assoc]; rfl
  rw [← X.y_place, h.mem_iff _ d (u c)]
  refine (X.z_form _).mem_of_monomials (G.comap ((AddMonoidHom.mulRight (monomial μ (y c))).comp (map (Int.castRingHom S)).toAddMonoidHom))
    fun ν b => ?_
  show map (Int.castRingHom S) (monomial ν 1) * _ ∈ G
  rw [map_monomial, monomial_mul_monomial, map_one, one_mul]
  exact easy (by rw [← d, pencilDegree_add, b, add_left_comm]; rfl) (u c) (by simp [b, line_place])

end Nets.Cover

end SteinbergRankThree.Picard.Slices
