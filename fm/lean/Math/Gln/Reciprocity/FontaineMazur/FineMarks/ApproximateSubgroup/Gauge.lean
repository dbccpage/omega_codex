import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.ApproximateSubgroups
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.EqualBlocks

noncomputable section

open Function Set Real FontaineMazurTheory.Traces
open scoped Pointwise

namespace FontaineMazurTheory.Fine

variable {I J : Type*} {Ω α β A B : I → Type}

class BoundedPrimes (A : I → Type) : Prop where
  exists_bound : ∃ ℓ : ℕ, ∀ i, ∀ p : ℕ, p.Prime → p ∣ Nat.card (A i) → p ≤ ℓ

theorem BoundedPrimes.of_dvd (h : BoundedPrimes A) (dvd : ∀ i, ∃ n, Nat.card (B i) ∣ Nat.card (A i) ^ n) :
    BoundedPrimes B :=
  ⟨h.1.imp fun _ h i p hp d => let ⟨_, e⟩ := dvd i; h i p hp (hp.dvd_of_dvd_pow (d.trans e))⟩

theorem BoundedPrimes.comap (h : BoundedPrimes A) (p : J → I) : BoundedPrimes fun j => A (p j) :=
  ⟨h.1.imp fun _ h _ => h _⟩

instance {α : Type} [Finite α] [Nonempty α] : BoundedPrimes fun _ : I => α :=
  ⟨_, fun _ _ _ => Nat.le_of_dvd Nat.card_pos⟩

instance [a : BoundedPrimes A] [b : BoundedPrimes B] : BoundedPrimes fun i => A i × B i := by
  obtain ⟨ℓ, a⟩ := a
  obtain ⟨m, b⟩ := b
  refine ⟨max ℓ m, fun i p hp d => ?_⟩
  rw [Nat.card_prod, hp.dvd_mul] at d
  exact le_max_iff.2 (d.imp (a i p hp) (b i p hp))

instance {ι : I → Type} [∀ i, Finite (ι i)] [a : BoundedPrimes A] : BoundedPrimes fun i => ι i → A i :=
  a.of_dvd fun _ => ⟨_, Nat.card_fun.dvd⟩

namespace Scale

variable (S : Scale I) [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]

structure IsGauge (κ : ∀ i, A i → α i) (K : ∀ i, Set (A i)) : Prop where
  approx : S.IsApprox K
  uniform : ∀ i, IsUniform (κ i)
  exists_centre : ∃ g, S.Determines κ g ∧ S.Within (fun i x => x - g i x) K
  translate : S.Determines (fun i (x : A i × K i) => x.1) fun i x => κ i (x.1 + x.2)

variable {S} {κ : ∀ i, A i → α i} {κ' : ∀ i, B i → β i} {K K' : ∀ i, Set (A i)} {L : ∀ i, Set (B i)}
  {f g : ∀ i, Ω i → A i} {θ : ∀ i, A i → B i}

theorem IsAlmostHom.symm {e : ∀ i, A i ≃ B i} (h : S.IsAlmostHom fun i => e i) :
    S.IsAlmostHom fun i => (e i).symm := by
  have := (h.map_sub (fun i (x : B i × B i) => (e i).symm (x.1 + x.2)) _).trans
    (Close.rfl.sub (h.map_add (fun i x => (e i).symm x.1) fun i x => (e i).symm x.2))
  exact ⟨⟨by simpa using (this.fewValues_of_close (fewValues_of_eq_zero (by simp))).map fun i => (e i).symm⟩⟩

namespace IsGauge

theorem determines (h : S.IsGauge κ K) (w : S.Within (fun i x => f i x - g i x) K) :
    S.Determines g fun i x => κ i (f i x) := by
  obtain ⟨s, c, mem⟩ := w
  have : S.Close g fun i x => f i x - s i x := c.symm.of_sub fun _ _ => by abel
  simpa using this.determines.trans (h.translate.comp fun i x => (f i x - s i x, ⟨s i x, mem i x⟩))

theorem of_determines (approx : S.IsApprox K) (uniform : ∀ i, IsUniform (κ i))
    (centre : ∃ g, S.Determines κ g ∧ S.Within (fun i x => x - g i x) K)
    (h : ∀ (Ω : I → Type) (f g : ∀ i, Ω i → A i), S.Within (fun i x => f i x - g i x) K →
      S.Determines g fun i x => κ i (f i x)) : S.IsGauge κ K :=
  ⟨approx, uniform, centre, h _ _ _ (within_of_mem fun i x => by simp)⟩

theorem determines_of_maps (h : S.IsGauge κ K) (h' : S.IsGauge κ' L) (hθ : S.IsAlmostHom θ) (m : S.Maps θ K L) :
    S.Determines κ fun i x => κ' i (θ i x) :=
  let ⟨g, d, w⟩ := h.exists_centre
  (d.map θ).trans (h'.determines ((hθ.map_sub _ g).symm.within (m.within hθ w)))

theorem congr (h : S.IsGauge κ K) (le : S.Maps (fun _ x => x) K K') (ge : S.Maps (fun _ x => x) K' K) :
    S.IsGauge κ K' :=
  of_determines (h.approx.congr le ge) h.uniform (h.exists_centre.imp fun _ h => ⟨h.1, le.within isAlmostHom_id h.2⟩)
    fun _ _ _ w => h.determines (ge.within isAlmostHom_id w)

theorem image (h : S.IsGauge κ K) {e : ∀ i, A i ≃ B i} (he : S.IsAlmostHom fun i => e i) :
    S.IsGauge (fun i x => κ i ((e i).symm x)) fun i => e i '' K i := by
  obtain ⟨g, d, w⟩ := h.exists_centre
  refine of_determines (h.approx.image he) (fun i => (h.uniform i).comp_equiv _)
    ⟨_, (d.map fun i => e i).comp fun i => (e i).symm, ?_⟩ fun Ω f g w => ?_
  · simpa using ((he.map_sub _ g).symm.within (maps_image.within he w)).comp fun i => (e i).symm
  · exact (Determines.refl.map fun i => (e i).symm).trans (h.determines
      ((he.symm.map_sub f g).symm.within (Maps.within (maps_of_mem (by simp)) he.symm w)))

theorem prod (h : S.IsGauge κ K) (h' : S.IsGauge κ' L) :
    S.IsGauge (fun i (x : A i × B i) => (κ i x.1, κ' i x.2)) fun i => K i ×ˢ L i := by
  obtain ⟨g, d, w⟩ := h.exists_centre
  obtain ⟨g', d', w'⟩ := h'.exists_centre
  refine of_determines (h.approx.prod h'.approx) (fun i => (h.uniform i).prodMap (h'.uniform i))
    ⟨fun i x => (g i x.1, g' i x.2), (Determines.refl.fst.trans (d.comp _)).prod (Determines.refl.snd.trans (d'.comp _)),
      within_prod.2 ⟨w.comp fun _ => Prod.fst, w'.comp fun _ => Prod.snd⟩⟩ fun Ω f g w => ?_
  exact ((Determines.refl.map fun _ => Prod.fst).trans (h.determines (within_prod.1 w).1)).prod
    ((Determines.refl.map fun _ => Prod.snd).trans (h'.determines (within_prod.1 w).2))

theorem pull {T : Scale J} (h : S.IsGauge κ K) {p : J → I} (hp : ∀ {f}, S.Small f → T.Small fun j => f (p j)) :
    T.IsGauge (fun j => κ (p j)) fun j => K (p j) :=
  let ⟨_, d, w⟩ := h.exists_centre
  ⟨h.approx.pull hp, fun _ => h.uniform _, ⟨_, d.pull hp, w.pull hp⟩, h.translate.pull hp⟩

theorem size [∀ i, Finite (A i)] (h : S.IsGauge κ K) :
    S.Small fun i => |log (Nat.card (A i)) - logRange (κ i) - log (K i).ncard| := by
  obtain ⟨g, d, w⟩ := h.exists_centre
  refine Small.max ((d.logRange_le.add w.logRange_le).mono fun i => ?_) ?_
  · have := logRange_prod_le (g i) fun x => x - g i x
    rw [logRange_of_injective fun x y e => by grind] at this
    linarith
  choose W frame using fun i => (h.uniform i).exists_isFrame
  have := fun i => (h.approx.nonempty i).to_subtype
  have few : S.HasSmallRange fun i (x : K i) => κ i x :=
    (h.determines (g := fun _ _ => 0) (within_of_mem (by simp))).smallRange_of_determines (hasSmallRange_const _)
  refine few.small.mono fun i => ?_
  have a := logRange_prod_le (fun x : K i => κ i x) fun x => W i x
  have b : logRange (fun x : K i => W i x) ≤ logRange (W i) :=
    logRange_le_log_ncard (finite_range _) fun _ => mem_range_self _
  rw [logRange_of_injective fun x y e => Subtype.ext ((frame i).injective e), Nat.card_coe_set_eq] at a
  linarith [(frame i).logRange_add]

end IsGauge

theorem IsAlmostHom.isGauge (h : S.IsAlmostHom θ) (uniform : ∀ i, IsUniform (θ i)) :
    S.IsGauge θ fun i => almostKer (θ i) :=
  .of_determines h.isApprox_ker uniform
    ⟨_, Determines.refl.map fun i => invFun (θ i), within_of_mem fun _ x => ⟨x, _, (invFun_eq ⟨x, rfl⟩).symm, rfl⟩⟩
    fun _ f g w => (Determines.refl.map θ).trans
      (Close.symm ⟨(h.map_sub f g).symm.fewValues_of_close (h.within_ker.1 w)⟩).determines

theorem _root_.FontaineMazurTheory.Fine.isFrame_retract {A B : Type} [AddCommGroup A] [AddCommGroup B] {j : B → A} (ρ : A →+ B)
    (inv : ∀ b, ρ (j b) = b) : IsFrame (fun x => x - j (ρ x)) ρ :=
  ⟨fun x y => ⟨x - j (ρ x) + j (ρ y), by simp [inv]⟩, fun x y e e' => by simpa [e'] using e⟩

theorem IsAlmostHom.isGauge_range {j : ∀ i, B i → A i} (h : S.IsAlmostHom j) (ρ : ∀ i, A i →+ B i)
    (inv : ∀ i b, ρ i (j i b) = b) : S.IsGauge (fun i x => x - j i (ρ i x)) fun i => range (j i) :=
  have k := isAlmostHom_id.sub (h.comp (isAlmostHom ρ))
  (k.isGauge fun i => (isFrame_retract (ρ i) (inv i)).left).congr (within_range.2 ⟨_, ⟨k.within_ker.1 within_self⟩⟩)
    (maps_range.2 (k.within_ker.2 (fewValues_of_eq_zero (by simp [inv]))))

theorem IsApprox.isGauge [∀ i, Finite (A i)] [primes : BoundedPrimes A] (h : S.IsApprox K) :
    S.IsGauge (fun i => gaugeOf (K i)) K := by
  obtain ⟨ℓ, hℓ⟩ := primes
  choose r centres blocks using fun i => gaugeOf_spec (h.nonempty i)
  have big : S.Within (fun i (x : ↥(K i ∪ (K i - K i))) => (x : A i)) K := by
    have (i) (x : ↥(K i ∪ (K i - K i))) : ∃ b : Bool, x - (bif b then (h.nonempty i).some else 0) ∈ K i - K i :=
      x.2.elim (fun hx => ⟨true, sub_mem_sub hx (h.nonempty i).some_mem⟩) fun hx => ⟨false, by simpa using hx⟩
    choose b mem using this
    simpa using h.add (h.of_mem_sub mem) (h.of_hasSmallRange ((hasSmallRange_of_finite b).map fun i b => bif b then (h.nonempty i).some else 0))
  have w : S.Within (fun i x => x - r i x) K := big.comp fun i x => ⟨_, (centres i).sub_mem x⟩
  obtain ⟨m, small, le⟩ : ∃ m : I → ℕ, S.Small (fun i => log (m i)) ∧
      ∀ i, (K i ∪ (K i - K i)).ncard ≤ m i * blockLength (K i) := by
    obtain ⟨g, c, mem⟩ := big
    refine ⟨fun i => Nat.card (range fun x => x.1 - g i x) * (ℓ + 1),
      (c.few.small.add (S.small_const _)).mono fun i => log_natCast_mul_le .., fun i => ?_⟩
    grw [mul_assoc, ← le_mul_blockLength (h.nonempty i) ℓ.succ_pos fun p hp d => (hℓ i p hp d).trans ℓ.le_succ]
    exact (ncard_le_ncard (t := (range fun x => x.1 - g i x) + K i) fun x hx =>
      ⟨_, ⟨⟨x, hx⟩, rfl⟩, _, mem i ⟨x, hx⟩, sub_add_cancel ..⟩).trans natCard_add_le
  have back : S.Determines r fun i => gaugeOf (K i) := by
    refine ⟨_, fun i x => gaugeOf (K i) x % (m i + 1), fewValues_of_lt (n := fun i => m i + 1) ?_ fun i x =>
      Nat.mod_lt _ (Nat.succ_pos _), fun i x y e e' => ?_⟩
    · refine (small.add (S.small_const (log (2 : ℕ)))).mono fun i => ?_
      obtain e | pos := (m i).eq_zero_or_pos
      · simp [e, log_nonneg]
      · exact (log_natCast_mono (by omega)).trans (log_natCast_mul_le ..)
    · have := (blocks i).near x y _ e' (((centres i).card_le x).trans (le i))
      have := (blocks i).near y x _ e'.symm (((centres i).card_le y).trans (le i))
      exact Nat.ModEq.eq_of_abs_lt e (abs_lt.2 (by dsimp only; omega))
  refine .of_determines h (fun i x y => by rw [(blocks i).card, (blocks i).card]) ⟨r, ?_, w⟩ fun Ω f g near => ?_
  · choose c hc using fun i => (blocks i).two
    exact ⟨_, c, hasSmallRange_of_finite c, fun i x y e e' => hc i x y e' (by rw [e])⟩
  obtain ⟨s, c, mem⟩ := h.sub (w.comp f) near
  refine .trans ⟨_, _, c.few, fun i x y e e' => ?_⟩ (back.comp f)
  rw [← (centres i).add (f i x) _ (mem i x), ← (centres i).add (f i y) _ (mem i y)]
  congr 1
  grind

end Scale

end FontaineMazurTheory.Fine
