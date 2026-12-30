import Gln.GaussianModel.MaassForms.TwoLegs.Square.TwoLegs
import Gln.GaussianModel.MaassForms.TwoLegs.Square.ArtinThetaCodes

noncomputable section
namespace Maass.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology
open GaussianFoundations.Ideles (Place pnorm primeClass)

namespace Square
variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} {Z : Flow} {div : Place F → L.Div}
  {ι : Type} {N : Cover Θ Z} {G : Subgroup Z}

variable (F) in
theorem exists_primes : ∃ 𝔭 : ℕ → Place F, (∀ m, (pnorm (𝔭 m)).Prime) ∧ Tendsto (fun m => primeClass (𝔭 m)) atTop (fine F) := by
  choose v big using fun m : ℕ => show ∃ v : Ideles.DegOne F, (m : ℝ) ≤ pnorm v.1 from
    ((PrimeFacts.exists_prime (K := F) 2 one_lt_two).and (eventually_ge_atTop (m : ℝ))).exists.elim fun _ ⟨⟨v, a, _⟩, b⟩ => ⟨v, b.trans a.le⟩
  exact ⟨fun m => v m, fun m => (v m).2, tendsto_comap_iff.2 (by
    simpa [Function.comp_def] using Real.tendsto_log_atTop.comp (tendsto_atTop_mono big tendsto_natCast_atTop_atTop))⟩

variable (N) in
theorem likely_finite : ∀ᶠ x in likely Θ.primes, ¬∀ t, ∃ u ∈ N.act.periods x.2, Z.pos u = t := by
  obtain ⟨s, t, ne⟩ := Θ.exists_ne
  filter_upwards [(N.unramified (N.le (Θ.mem s)) (N.le (Θ.mem t))).eventually_ne (dist_ne_zero.2 ne)] with x ne h
  obtain ⟨u, m, p⟩ := h (s - t)
  exact ne (by simpa [N.act_theta, p] using m _ _ (N.le (Θ.mem t)))

theorem Family.exists_artin (C : Family div ι N) {κ : Type} {V : κ → ℝ → L.Sub Unit} (fl : Flows F N G V) (two : Module.finrank ℚ F = 2) {ℓ : ℕ}
    (ker : ∀ c, (1, c) ∈ C.rel ↔ c ∈ unitsAt F ℓ) (normal : ∀ g ∈ G, ∀ z c, (z, c) ∈ C.rel → (g * z * g⁻¹, c) ∈ C.rel) :
    ∃ A : Artin F N ℓ, A.rel = C.rel ∧ A.group = G := by
  have units c (r : (1, c) ∈ C.rel) : c ∈ Ideles.U F 1 := ((ker c).1 r).imp fun _ h => ⟨h.1.1, h.2⟩
  have proper : G ≠ ⊤ := fun e => C.not_normal two units fun g => normal g (by simp [e])
  have index : G.index = 2 := ((Nat.dvd_prime Nat.prime_two).1 fl.index).resolve_left (mt Subgroup.index_eq_one.1 proper)
  have le {z c} (r : (z, c) ∈ C.rel) : z ∈ G := by_contra fun n => C.not_normal two units fun g w d s => by
    by_cases m : g ∈ G
    · exact normal g m w d s
    · simpa [mul_assoc, mul_comm d] using normal (g * z) ((G.mul_mem_iff_of_index_two index).2 (iff_of_false m n)) (z⁻¹ * w * z) (c⁻¹ * d * c)
        (mul_mem (mul_mem (inv_mem r) s) r)
  have cases := C.factors.split_or_inert two
  have ge : G ≤ C.rel.map (.fst ..) := by
    obtain ⟨y, r⟩ := C.surjective (Ideles.real F 1)
    refine le_of_periods N index fl.closed (isClosed_of_closure_subset fun z m => ?_) ⟨_, r, rfl⟩ (r.1.trans (by simp))
      (fun g m _ ⟨p, r, e⟩ => e ▸ ⟨_, normal g m _ _ r, rfl⟩) fun r p => ?_
    · have k := isCompact_closedBall (Z.pos z) 1
      refine Set.image_mono Set.inter_subset_right <| ((((Z.isCompact_preimage_pos k).prod (Ideles.Facts.isCompact_preimage_pos k)).inter_right C.closed).image
        continuous_fst).isClosed.closure_subset <| mem_closure_iff_frequently.2 <| ((mem_closure_iff_frequently.1 m).and_eventually
        (Z.continuous_pos.tendsto z (Metric.closedBall_mem_nhds _ one_pos))).mono ?_
      rintro _ ⟨⟨p, r, rfl⟩, b⟩
      exact ⟨p, ⟨⟨b, Set.mem_preimage.2 (r.1 ▸ b)⟩, r⟩, rfl⟩
    · filter_upwards [C.near_frobenius p, fl.frob, C.factors.likely_selects, likely_of_ae (D := Θ.primes)
        (Q := fun x => Splits F x.1 → ∀ 𝔭 ∈ primesAbove F x.1, pnorm 𝔭 = x.1) (cases.mono fun p h => .of_forall fun _ s => by
          obtain ⟨-, _, _, -, a, b, e⟩ := h.resolve_right (·.1 s); simp [e, a, b])] with x near frob ⟨𝔭, sel⟩ deg u per pos m
      exact (near u per pos 𝔭 ⟨deg (((frob u per pos).1 m).resolve_right proper) 𝔭 sel.mem, sel⟩).imp fun z h => ⟨⟨_, h.1, rfl⟩, h.2⟩
  refine ⟨⟨C.rel, G, C.closed, (·.1), C.surjective, ⟨fun m => by simpa using ge m, fun ⟨_, r⟩ => le r⟩, index, ker _, fun n => eventually_primesAbove.1 ?_⟩, rfl, rfl⟩
  filter_upwards [C.exact_frobenius n units (N.exists_period.and (fl.frob.and (likely_finite N))), cases] with p ex cases 𝔭 above
  obtain ⟨v, ⟨⟨u, per, pos⟩, frob, fin⟩, exact⟩ := ex 𝔭 above
  replace frob := (frob u per pos).trans (or_iff_left proper)
  obtain ⟨f, e, iff, m⟩ : ∃ f, pnorm 𝔭 = p.1 ^ f ∧ (u ∈ G ↔ f = 1) ∧ u ^ f ∈ G := by
    obtain ⟨s, _, _, -, a, b, e⟩ | ⟨s, _, a, e⟩ := cases <;> simp only [e, Finset.mem_insert, Finset.mem_singleton] at above
    · exact ⟨1, by obtain rfl | rfl := above <;> simpa, by simp [frob.2 s]⟩
    · exact ⟨2, above ▸ a, by simpa using mt frob.1 s, G.sq_mem_of_index_two index u⟩
  obtain ⟨c, r⟩ : ∃ c, (u ^ f, c) ∈ C.rel := by simpa using ge m
  exact ⟨p, f, v, e, fin, u, per, pos, iff, exact _ ((periodGroup N v).pow_mem per f) (by simp [e, pos]) c r⟩

def UniformLegs (N : Cover Θ Z) (H : Subgroup (Z × Cl F)) (V : ι → Cl F → L.Sub Unit) : Prop :=
  ∀ (I : Finset ι) (R : Set Site), R.Countable → ∀ ε > 0, ∃ (S : ι → L.Sub Unit) (K : L.Sub Unit), (∀ i, N.field (S i)) ∧ N.field K ∧ rk K < 1 ∧ On Rᶜ K ∧
    ∀ᶠ c in fine F, ∀ z, (z, c) ∈ H → ∀ i ∈ I, dist (S i ⊔ N.act z K) (V i c ⊔ N.act z K) ≤ ε * (1 - rk K)

theorem eventually_artin [Countable ι] {V : ι → Cl F → ℝ → L.Sub Unit} {ℓ : ℕ} (two : Module.finrank ℚ F = 2) (h : Factors Θ.primes div) (b : ∀ i, IsBox div (V i))
    (fixed : ∀ u ∈ unitsAt F ℓ, ∀ i c, ∀ s > 0, V i (c * u) s = V i c s)
    (only : ∀ u, Ideles.pos u = 0 → (∀ i, Tendsto (fun c => dist (V i (c * u) 1) (V i c 1)) (fine F) (𝓝 0)) → u ∈ unitsAt F ℓ) :
    ∀ᶠ N in covers Θ, ∀ G, Flows F N.2 G (fun p : ι × Cl F => V p.1 p.2) → ∃ A : Artin F N.2 ℓ, A.group = G ∧ UniformLegs N.2 A.rel fun i c => V i c 1 := by
  obtain ⟨𝔭, prime, far⟩ := exists_primes F
  replace far := far.mono_left (Ultrafilter.of_le _)
  obtain ⟨R, cR, on, lim⟩ := exists_isLimit b h (Ultrafilter.of_le _) far
  have large : Tendsto 𝔭 (Ultrafilter.of (atTop : Filter ℕ)) (comap (fun 𝔭 => Ideles.pos (primeClass 𝔭)) atTop) :=
    tendsto_comap_iff.2 ((tendsto_comap (f := Ideles.pos)).comp far)
  replace large := large.mono_right ((comap_mono atTop_le_cofinite).trans (comap_cofinite_le _))
  filter_upwards [lim] with ⟨Z, N⟩ ⟨A, a⟩ G fl
  have legs : UniformLegs N (a.family h).rel fun i c => V i c 1 := fun I T cT ε e => by
    obtain ⟨K, k, lt, o, ex⟩ := a.exists_legs h prime large fl two b (fun i c => on i c 1 one_pos) I e
    have ex i : ∃ S, N.field S ∧ (i ∈ I → ∀ᶠ c in fine F, ∀ z, (z, c) ∈ (a.family h).rel → dist (S ⊔ N.act z K) (V i c 1 ⊔ N.act z K) ≤ ε * (1 - rk K)) :=
      (em (i ∈ I)).elim (fun m => (ex i m).imp fun _ s => ⟨s.1, fun _ => s.2⟩) fun m => ⟨⊤, Class.top _, (absurd · m)⟩
    choose S mem near using ex
    obtain ⟨U, sub, cU, oU⟩ := o
    obtain ⟨g, fix, d⟩ := exists_perm_disjoint cR cU (cT.mono Set.sdiff_subset) (Set.disjoint_sdiff_left (t := T))
    refine ⟨fun i => perm g (S i), perm g K, by simpa using mem, by simpa using k, by simpa using lt, On.mono (On.image ⟨U, le_rfl, cU, oU⟩ g) ?_,
      (I.eventually_all.2 near).mono fun c near z r i m => ?_⟩
    · rintro _ ⟨s, m, rfl⟩ t
      exact d.notMem_of_mem_left ⟨t, fun r => sub m (g.injective (fix _ r) ▸ r)⟩ ⟨s, m, rfl⟩
    · obtain ⟨W, sub, -, e⟩ := on i c 1 one_pos
      beta_reduce
      rw [← e g fun s m => fix s (sub m), PartialFieldEmb.map_perm _ _ k, ← Hom.map_sup, ← Hom.map_sup, Emb.dist_eq, Emb.rk_eq]
      exact near i m z r
  refine ((a.family h).exists_artin fl two (ℓ := ℓ) (fun u => ⟨fun r => ?_, fun m => ?_⟩) fun g m z c => a.conj_mem h fl m).imp
    fun B e => by exact ⟨e.2, e.1 ▸ legs⟩
  · refine only u (by simpa using r.1.symm) fun i => Metric.tendsto_nhds.2 fun ε e => ?_
    obtain ⟨S, K, -, k, lt, o, near⟩ := legs {i} R cR (ε / 3) (by positivity)
    filter_upwards [near, (tendsto_mul_fine u).eventually near] with c x y
    obtain ⟨z, s⟩ := (a.family h).surjective c
    have := (dist_triangle_left ..).trans (add_le_add (y z (by simpa using mul_mem r s) i (by simp)) (x z s i (by simp)))
    have ind c := On.indep_compl (on i c 1 one_pos) (N.act.on z k o)
    have eq := dist_sup_pow (ind (u * c)) (ind c)
    rw [PartialRankEmbedding.rk_eq _ k, show (N.act z K).pow Unit = N.act z K by simp] at eq
    rw [Real.dist_0_eq_abs, abs_dist, mul_comm]
    nlinarith
  · exact ⟨Z.pos_one.trans (Ideles.pos_of_U (N := 1) (m.imp fun _ h => ⟨h.1.1, h.2⟩)).symm,
      fun i c => (N.act.one_apply (a.mem i c)).trans (a.invariant (fixed u m i) c).symm⟩

end Square

instance : Squares := ⟨fun {F _ _ L _ _ _ _ Θ div ι _ V 𝒱 π ℓ} two _ h free far b flows _ fixed only => by
  replace far c := (Square.tendsto_mul_fine c).comp (far.mono_left free)
  filter_upwards [flows, Square.eventually_artin two h b fixed fun u p t => only u p fun i c => by
    simpa only [Function.comp_def, mul_right_comm] using (t i).comp (far c)] with N ⟨G, fl⟩ ex
  obtain ⟨A, rfl, legs⟩ := ex G fl
  refine ⟨A, fl, fun I R r ε e => ?_⟩
  obtain ⟨S, K, s, k, lt, o, near⟩ := legs I R r ε e
  exact ⟨S, K, s, k, by rintro rfl; simp at lt, o, fun c => (far c).eventually near⟩⟩

end Maass.Legs
