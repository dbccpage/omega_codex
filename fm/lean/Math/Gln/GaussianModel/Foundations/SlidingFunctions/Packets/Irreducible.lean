import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Matching
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Clifford
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Neat

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology Set Matrix
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : ℚ_[ℓ] →+* ℂ} {H N : Subgroup GalQ} {f u v x : GalQ → ℂ} {w : ℤ} {φ ψ χ : Z → ℂ} {P : Finset (Z → ℂ)}

theorem IsPacket.nonempty {H d} (h : IsPacket H d P) (pos : 0 < d) : P.Nonempty := Finset.nonempty_of_sum_ne_zero (h.sum.trans_ne (by positivity))

theorem IsPacket.eq_of_subset {H d} (h : IsPacket H d P) (m : χ ∈ P) (all : ∀ ψ ∈ P, ψ = χ) : packet d P = χ := by
  obtain rfl := Finset.eq_singleton_iff_unique_mem.2 ⟨m, all⟩
  obtain rfl : dim χ = d := by simpa using h.sum
  simp [packet, (h.unitary χ m).isIrr.dim_pos.ne']

theorem exists_approach_in (o : IsOpen (H : Set GalQ)) (g : pre T H) : ∃ f : Filter (pre T H), f.NeBot ∧ Tendsto (↑) f (cofiniteFrobeniusFilter T) ∧
    Tendsto (T.galois ·.1) f (𝓝 (T.galois g)) ∧ ∀ {n} (π : pre T H →ₜ* unitaryGroup (Fin n) ℂ), IsIrreducible (matrices π) → Tendsto π f (𝓝 (π g)) := by
  obtain ⟨f, le, ne, gal, lim⟩ := exists_approach T g
  have := finiteIndex_of_isOpen o
  refine ⟨f.comap (↑), ne.comap_of_range_mem (mem_of_superset (gal (o.mem_nhds g.2)) fun z m => ⟨⟨z, m⟩, rfl⟩), tendsto_comap.mono_right le,
    gal.comp tendsto_comap, fun π irr => tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_)⟩
  simpa [Function.comp_def, trace_mul_single] using (lim _ (translates_le_periodic (IsUnitary.periodic ⟨_, π, irr, rfl⟩ (isOpen_pre T o))
    ((Characters.mem_translates_char irr.semisimple).2 ⟨single j i 1, rfl⟩))).comp (tendsto_comap (f := ((↑) : pre T H → Z)))

variable [Calculus] [IntegerFacts] [Relations] [Weights] [Earlier T]

theorem exists_isUnitary_matches_of_neat (h : IsMotive ι N v) (wt : OfWeight v w) (neat : ∀ σ ∈ N, HasNoRootOfUnityRatio {z | z ∈ eigen v σ}) :
    ∃ ψ, IsUnitary (pre T N) ψ ∧ Matches T w v ψ := by
  obtain ⟨P, has⟩ := exists_hasPacket T h wt
  have pos := h.isIrr.dim_pos
  have := (has.nonempty pos).to_subtype
  choose n π irr eq using fun χ : P => has.unitary χ χ.2
  have d (χ : P) : dim χ.1 = n χ := eq χ ▸ (dim_char (matrices (π χ))).trans (by simp)
  obtain ⟨χ, le⟩ := exists_large (d := dim v) (fun χ => (irr χ).1) (MonoidHom.pi fun χ => (π χ).toMonoidHom)
    (fun g => have ⟨f, _, le, _, lim⟩ := exists_approach_in T h.isOpen g
      mem_closure_of_tendsto (tendsto_pi_nhds.2 fun χ => lim _ (irr χ))
        (image_mem_map (le.eventually ((eventually_eigen T h.isChar wt).and has.agrees))))
    (span_pi (ρ := fun χ => matrices (π χ)) irr (by simp [eq])) fun g ⟨norm, e⟩ => by
      refine ⟨(eigen v (T.galois g)).map (· / (size w g.1 : ℂ)), by simpa using h.isChar.card_eigen g.2, by simp +contextual [norm g.2], fun k pos => ?_, fun k => ?_⟩
      · exact Multiset.forall_mem_map_iff.2 fun a i => Multiset.forall_mem_map_iff.2 fun b j e => by rw [neat _ g.2 k pos i j (by simpa [div_pow] using e)]
      rw [← eigen_of_powers h.isChar g.2 e, packet, ← P.sum_coe_sort, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [d, ← eq, Pi.smul_apply, ← Subgroup.coe_pow, char_coe]
      simp [← mul_assoc, mul_div_cancel₀, pos.ne']
  refine ⟨χ, has.unitary χ χ.2, has.eq_of_subset χ.2 (fun ψ m => by_contra fun ne => ?_) ▸ has.agrees⟩
  have := (Finset.add_le_sum (f := (dim · ^ 2)) (by simp) m χ.2 ne).trans has.sum.le
  have := (has.unitary ψ m).isIrr.dim_pos
  rw [← d] at le; nlinarith

theorem HasPacket.mem_translates (has : HasPacket T H w u P) (c : IsChar H f) (wt : OfWeight f w) (mot : ∀ u ∈ pieces H f, IsMotive ι H u)
    (h : Matches T w f φ) (per : φ ∈ Packets.periodic Z) (m : u ∈ pieces H f) (i : χ ∈ P) : χ ∈ translates (pre T H) φ := by
  classical
  choose! Q all using fun u m => exists_hasPacket T (mot u m) (wt.of_mem c m)
  simp only [← mem_parts] at all m
  have e := h.unique (ψ := ∑ u ∈ parts H f, (mult H f u : ℂ) • packet (dim u) (Q u))
    (by simpa only [Nat.cast_smul_eq_nsmul, c.sum_parts] using Matches.sum fun u m => (all u m).agrees.smul (mult H f u)) per
    (Submodule.sum_smul_mem _ _ fun u m => (all u m).periodic)
  obtain ⟨un, eq⟩ := expand (isOpen_pre T (mot u (mem_parts.1 m)).isOpen) per (e ▸ Submodule.sum_smul_mem _ _ fun u m => (all u m).mem_classes)
  suffices ne : coefs (pre T H) φ χ ≠ 0 from (eq _ subset_rfl).1 ▸
    mem_translates_sum (fun χ m => (un χ (Finsupp.mem_support_iff.1 m)).1.isIrr) (Finsupp.mem_support_iff.2 ne) ne
  have pos := (isIrr_of_mem (mem_parts.1 m)).dim_pos
  refine Complex.ne_zero_of_re_pos ?_
  rw [e, map_sum, Finset.sum_apply', Complex.re_sum]
  refine Finset.sum_pos' (fun u m => ?_) ⟨u, m, ?_⟩
  · by_cases i : χ ∈ Q u <;> simp [(all u m).coefs_eq, i]; positivity
  rw [(all u m).agrees.unique has.agrees (all u m).periodic has.periodic]
  simp [has.coefs_eq, i, mult_pos.2 (mem_parts.1 m), pos, (has.unitary χ i).isIrr.dim_pos]

omit [IntegerFacts] [Relations] [Weights] in
theorem induce_stable [N.Normal] [N.FiniteIndex] (le : N ≤ H) (c : IsChar N f) (cls : f ∈ classes ℂ H) (mot : ∀ v ∈ pieces N f, IsMotive ι N v) :
    induce N H f = (N.relIndex H : ℂ) • f ∧ (∀ u ∈ pieces H (induce N H f), IsMotive ι H u) ∧
      translates H f ⊓ classes ℂ H ≤ .span ℂ (parts H (induce N H f)) := by
  have e : induce N H f = (N.relIndex H : ℂ) • f := by rw [← c.unit_mul, induce_mul cls, induce_unit, smul_mul_assoc, Nat.cast_smul_eq_nsmul]
  refine ⟨e, fun u m => ?_, .trans (inf_le_inf_right _ (translates_le_of_mem ?_)) (Characters.inf_classes (c.induce le) le_rfl).le⟩
  · obtain ⟨v, i, m⟩ := Multiset.mem_bind.1 (c.pieces_induce le ▸ m)
    exact (mot v i).of_induce le m
  · exact (Submodule.smul_mem_iff _ (s := (N.relIndex H : ℂ)) (Nat.cast_ne_zero.2 (relIndex_ne_zero N H))).1 (e ▸ self_mem_translates)

theorem exists_partner [N.Normal] [N.FiniteIndex] (le : N ≤ H) (c : IsChar N f) (cls : f ∈ classes ℂ H) (mot : ∀ v ∈ pieces N f, IsMotive ι N v)
    (wt : OfWeight f w) {V : Submodule ℂ (Z → ℂ)} (m : x ∈ translates H f ⊓ classes ℂ H)
    (all : ∀ u ∈ pieces H (induce N H f), ∀ P, HasPacket T H w u P → packet (dim u) P ∈ V) : ∃ φ ∈ V, Matches T w x φ := by
  obtain ⟨-, mot, sub⟩ := induce_stable le c cls mot
  choose! P has using fun u m => exists_hasPacket T (mot u m) (wt.induce.of_mem (c.induce le) m)
  obtain ⟨a, -, rfl⟩ := Submodule.mem_span_finset.1 (sub m)
  simp only [← mem_parts] at all has
  exact ⟨_, V.sum_smul_mem a fun u m => all u m _ (has u m), .sum fun u m => (has u m).agrees.smul _⟩

theorem exists_coset [N.Normal] (mot : IsMotive ι N v) (wt : OfWeight v w) (un : IsUnitary (pre T N) ψ) (h : Matches T w v ψ) {g}
    (m : φ ∈ translates (pre T N) ψ) (tw : Twisted (pre T N) g φ) : ∃ x ∈ translates N v, Matches T w (fun σ => x (σ * T.galois g)) fun z => φ (z * g) := by
  have := mot.finiteIndex
  obtain rfl | ne := eq_or_ne φ 0
  · exact ⟨0, zero_mem _, .zero⟩
  obtain ⟨fixed, line⟩ := tw.unique un.isIrr m ne
  have fixed := (fixed ▸ h.conjugate g).inj h (comp_mem_adic mot.mem_adic (by fun_prop)) mot.mem_adic
  obtain ⟨x, m, tw, ne⟩ := exists_twisted mot.isIrr fixed
  have zero {σ} := eq_zero_of_mem_translates (g := σ) m fun _ => mot.isChar.eq_zero
  let C := conjugationStabilizer₂ v ⊓ conjugationStabilizer₂ fun σ => x (σ * T.galois g)
  have le : N ≤ C := fun y i => ⟨mot.isChar.mem_classes.2 y i, fun σ => by simp [mul_assoc, tw y i]⟩
  have mem : T.galois g ∈ C := by
    refine ⟨fun σ => by simpa [conjugate] using (congrFun fixed (T.galois g * σ)).symm, fun σ => ?_⟩
    by_cases i : T.galois g * σ * T.galois g ∈ N
    · simpa [mul_assoc] using tw _ i 1
    · exact (zero i).trans (zero (by rwa [‹N.Normal›.mem_comm_iff, ← mul_assoc])).symm
  have cls : v ∈ classes ℂ C := ⟨fun _ n => mot.isChar.eq_zero (mt (le ·) n), fun _ i => i.1⟩
  have single : ∀ u ∈ pieces N v, IsMotive ι N u := by simpa [mot.isIrr.pieces_eq]
  obtain ⟨e, above, -⟩ := induce_stable le mot.isChar cls single
  obtain ⟨Y, ⟨i, inv⟩, agree⟩ := exists_partner T le mot.isChar cls single wt (V := translates (pre T C) ψ ⊓ classes ℂ (pre T C))
    ⟨translate_mem_of_mem (translates_mono le m) mem, fun σ n => zero fun i => n ((C.mul_mem_cancel_right mem).1 (le i)), fun _ i => i.2⟩
    fun u m P has => ⟨Submodule.sum_smul_mem _ _ fun χ => (translates_le_of_mem (Submodule.smul_mem _ _ self_mem_translates) <|
      has.mem_translates T (mot.isChar.induce le) wt.induce above (e ▸ h.smul _) (Submodule.smul_mem _ _ (un.periodic (isOpen_pre T mot.isOpen))) m ·), has.mem_classes⟩
  obtain ⟨c, eq⟩ := line _ (unit_mul_mem (fun _ => un.isIrr.isChar.eq_zero) (translate_mem_of_mem i (inv_mem (x := g) mem)))
    (twisted_coset (fun y i => inv.2 y (le i)) g)
  have agree : Matches T w (fun σ => x (σ * T.galois g)) fun z => (c • φ) (z * g) := by
    convert agree.mul fun σ => unit N (σ * T.galois g) using 2
    · exact (congrFun (unit_mul fun _ => zero) _).symm
    · rw [← eq]; exact congr($(unit_congr (by simp)) * Y $(mul_inv_cancel_right ..))
  have : c ≠ 0 := fun e => ne <| funext fun σ => by
    simpa using congrFun (agree.inj (v := 0) (by simpa [e] using! Matches.zero)
      (comp_mem_adic (mem_adic_of_mem_translates mot.mem_adic m) (by fun_prop)) (zero_mem _)) (σ * (T.galois g)⁻¹)
  exact ⟨c⁻¹ • x, Submodule.smul_mem _ _ m, by simpa [Pi.smul_def, this] using agree.smul c⁻¹⟩

theorem exists_coefficient [N.Normal] (h : IsMotive ι H u) (wt : OfWeight u w) (le : N ≤ H) (o : IsOpen (N : Set GalQ)) (cls : unit N * u ∈ classes ℂ H)
    (neat : ∀ σ ∈ N, HasNoRootOfUnityRatio {z | z ∈ eigen u σ}) (has : HasPacket T H w u P) (m : χ ∈ P) : ∃ x ∈ translates H (unit N * u), Matches T w x χ := by
  have := finiteIndex_of_isOpen o
  have c := h.isChar.restrict le
  have mot (v) := h.of_restrict (w := v) le o
  have pure (v) := wt.restrict.of_mem (u := v) c
  choose! ψ un agree using fun v m => exists_isUnitary_matches_of_neat T (mot v m) (pure v m) fun σ i n pos => (neat σ i n pos).mono fun z e =>
    Multiset.subset_of_le (eigen_congr (v := u) (τ := σ) (by simp [pow_mem i])).le (Rankin.mem_eigen c m i e)
  obtain ⟨e, above, -⟩ := induce_stable le c cls mot
  have sum := Matches.sum (s := parts N (unit N * u)) fun v m => (agree v (mem_parts.1 m)).smul (mult N (unit N * u) v)
  simp only [Nat.cast_smul_eq_nsmul, c.sum_parts] at sum
  have chars (v) (m : v ∈ parts N (unit N * u)) := (un v (mem_parts.1 m)).isIrr.isChar.nsmul (mult N (unit N * u) v)
  have inside := translates_le_of_mem (Submodule.smul_mem _ _ self_mem_translates) <| has.mem_translates T (c.induce le) wt.restrict.induce above
    (e ▸ sum.smul _) (Submodule.smul_mem _ _ (sum_mem fun v m => nsmul_mem ((un v (mem_parts.1 m)).periodic (isOpen_pre T o)) _))
    (h.isIrr.mem_induce_restrict le) m
  let V : Submodule ℂ (Z → ℂ) :=
    { carrier := {φ | ∃ x ∈ translates H (unit N * u), Matches T w x φ}
      zero_mem' := ⟨0, zero_mem _, .zero⟩
      add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, add_mem a c, b.add d⟩
      smul_mem' := fun c _ ⟨_, a, b⟩ => ⟨_, Submodule.smul_mem _ c a, b.smul c⟩ }
  refine mem_of_cosets (V := V) (N := pre T N) (H := pre T H) (Subgroup.comap_mono le) (.sum chars) inside (has.unitary χ m).isIrr.isChar.mem_classes
    fun g i ψ' m φ inside tw => ?_
  obtain ⟨v, j, m⟩ := Multiset.mem_sum.1 (pieces_sum chars ▸ m)
  rw [mem_parts] at j
  rw [(un v j).isIrr.isChar.pieces_nsmul, (un v j).isIrr.pieces_eq] at m
  obtain rfl := Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul m)
  obtain ⟨x, m, agree⟩ := exists_coset T (mot v j) (pure v j) (un v j) (agree v j) inside tw
  exact ⟨_, translate_mem_of_mem (g := T.galois g) (translates_mono le (translates_le_of_mem (c.mem_translates j) m)) i, agree⟩

theorem exists_unitary (h : IsMotive ι H u) (wt : OfWeight u w) : ∃ χ, IsUnitary (pre T H) χ ∧ Matches T w u χ := by
  obtain ⟨F, sys, piece⟩ := id h
  obtain ⟨N, le, o, normal, A, neat, small⟩ := exists_neat_open_subgroup sys
  have := finiteIndex_of_isOpen o
  have := h.finiteIndex
  have c := h.isChar.restrict le
  have mot (v) := h.of_restrict (w := v) le o
  have cls : unit N * u ∈ classes ℂ H := ⟨fun σ n => by simp [h.isChar.eq_zero n],
    fun g i σ => by simp [h.isChar.mem_classes.2 g i, unit_congr (normal.mem_comm_iff (a := g))]⟩
  obtain ⟨-, above, -⟩ := induce_stable le c cls mot
  obtain ⟨P, has⟩ := exists_hasPacket T h wt
  obtain ⟨χ, m⟩ := has.nonempty h.isIrr.dim_pos
  have irr := (has.unitary χ m).isIrr
  obtain ⟨x, mem, agree⟩ := exists_coefficient T h wt le o cls
    (fun σ i n pos => (neat n pos).mono fun z e => small σ i z (Rankin.mem_eigen sys.isChar piece (le i) e)) has m
  have adic := mem_adic_of_mem_translates (mul_mem (unit_mem_adic o) h.mem_adic) mem
  have central : x ∈ classes ℂ H := ⟨fun _ => eq_zero_of_mem_translates mem cls.1, T.surjective.forall.2 fun g i σ => by
    have : x = conjugate (T.galois g) x :=
      agree.inj (conjugate_of_mem irr.isChar.mem_classes (g := g) i ▸ agree.conjugate g) adic (by exact comp_mem_adic adic (by fun_prop))
    rw [congrFun this, conjugate, inv_mul_cancel_left]⟩
  refine ⟨χ, has.unitary χ m, has.eq_of_subset m (fun ψ n => by_contra fun ne => ?_) ▸ has.agrees⟩
  obtain ⟨φ, ⟨per, eq⟩, other⟩ := exists_partner T le c cls mot wt.restrict
    (V := periodic Z ⊓ (((dim ψ : ℂ) • Finsupp.lapply χ).eqLocus ((dim χ : ℂ) • Finsupp.lapply ψ)).comap (coefs (pre T H))) ⟨mem, central⟩
    fun v i Q q => ⟨q.periodic, by
      obtain rfl | ne := eq_or_ne u v
      · simp [q.agrees.unique has.agrees q.periodic has.periodic, has.coefs_eq, m, n]; ring
      have no {χ} (m) : χ ∉ Q := mt (has.eq_of_mem q h (above v i) wt (wt.restrict.induce.of_mem (c.induce le) i) m) ne
      simp [q.coefs_eq, no m, no n]⟩
  obtain rfl := other.unique agree per ((has.unitary χ m).periodic (isOpen_pre T h.isOpen))
  simp [coefs_irr irr, ne, (has.unitary ψ n).isIrr.dim_pos.ne'] at eq

end GaussianFoundations.SlidingFunctions.Packets
