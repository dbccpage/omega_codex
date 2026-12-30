import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.AlmostHomomorphisms

noncomputable section

open Function Set Real FontaineMazurTheory.Traces
open scoped Pointwise

namespace FontaineMazurTheory.Fine

section

variable {A B α : Type} [AddCommGroup A] [AddCommGroup B]

def almostKer (κ : A → α) : Set A := {z | ∃ x y, κ x = κ y ∧ x - y = z}

def almostPreimage (θ : A → B) (L : Set B) : Set A := {z | ∃ x y, θ x - θ y ∈ L - L ∧ x - y = z}

def almostInter (K L : Set A) : Set A := almostPreimage (fun x => (x, x)) (K ×ˢ L)

theorem almostKer_hom (κ : A →+ B) : almostKer κ = κ.ker := by
  ext z
  exact ⟨fun ⟨x, y, e, h⟩ => by simp [← h, e], fun h => ⟨z, 0, by simpa using h, by simp⟩⟩

end

namespace Scale

variable {I J : Type*} (S : Scale I) {Ω Ω' α β A B C : I → Type} [∀ i, AddCommGroup (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]

def Within (f : ∀ i, Ω i → A i) (K : ∀ i, Set (A i)) : Prop := ∃ g, S.Close f g ∧ ∀ i x, g i x ∈ K i

def Maps (θ : ∀ i, α i → B i) (K : ∀ i, Set (α i)) (L : ∀ i, Set (B i)) : Prop :=
  S.Within (fun i (x : K i) => θ i x) L

structure IsApprox (K : ∀ i, Set (A i)) : Prop where
  nonempty : ∀ i, (K i).Nonempty
  within_sub : S.Within (fun i (x : K i × K i) => (x.1 - x.2 : A i)) K

variable {S} {f g : ∀ i, Ω i → A i} {K K' : ∀ i, Set (A i)} {L : ∀ i, Set (B i)} {θ κ : ∀ i, A i → B i}

theorem within_of_mem (h : ∀ i x, f i x ∈ K i) : S.Within f K := ⟨f, .rfl, h⟩

theorem within_self : S.Within (fun i (x : K i) => (x : A i)) K := within_of_mem fun _ x => x.2

theorem within_univ : S.Within f fun _ => univ := within_of_mem fun _ _ => trivial

theorem Close.within (c : S.Close f g) (h : S.Within g K) : S.Within f K := h.imp fun _ h => ⟨c.trans h.1, h.2⟩

theorem Within.of_eq (h : S.Within f K) (eq : ∀ i x, f i x = g i x) : S.Within g K := (close_of_eq eq).symm.within h

theorem Within.comp (h : S.Within f K) (u : ∀ i, Ω' i → Ω i) : S.Within (fun i x => f i (u i x)) K :=
  let ⟨_, c, mem⟩ := h
  ⟨_, c.comp u, fun i _ => mem i _⟩

theorem Within.of_exists (h : S.Within f K) {g : ∀ i, Ω' i → A i} (mem : ∀ i x, ∃ y, f i y = g i x) :
    S.Within g K := by
  choose u eq using mem
  exact (h.comp u).of_eq eq

theorem Within.mono (h : S.Within f K) (le : ∀ i, K i ⊆ K' i) : S.Within f K' :=
  h.imp fun _ h => ⟨h.1, fun i x => le i (h.2 i x)⟩

theorem Within.pull {T : Scale J} (h : S.Within f K) {p : J → I}
    (hp : ∀ {f}, S.Small f → T.Small fun j => f (p j)) : T.Within (fun j => f (p j)) fun j => K (p j) :=
  let ⟨_, c, mem⟩ := h
  ⟨_, c.pull hp, fun _ => mem _⟩

theorem Within.comap (h : S.Within f K) (p : J → I) : (S.comap p).Within (fun j => f (p j)) fun j => K (p j) :=
  h.pull (·.comap p)

theorem Maps.within (m : S.Maps θ K L) (hθ : S.IsAlmostHom θ) (h : S.Within f K) :
    S.Within (fun i x => θ i (f i x)) L :=
  let ⟨g, c, mem⟩ := h
  (hθ.close c).within (Within.comp m fun i x => ⟨g i x, mem i x⟩)

theorem maps_of_within (h : ∀ (Ω : I → Type) (f : ∀ i, Ω i → A i), S.Within f K → S.Within (fun i x => θ i (f i x)) L) :
    S.Maps θ K L := h _ _ within_self

theorem maps_of_mem {θ : ∀ i, α i → B i} {K : ∀ i, Set (α i)} (h : ∀ i, ∀ x ∈ K i, θ i x ∈ L i) : S.Maps θ K L :=
  within_of_mem fun i x => h i x x.2

theorem maps_id : S.Maps (fun _ x => x) K K := within_self

theorem maps_univ : S.Maps θ K fun _ => univ := within_univ

theorem Maps.trans {φ : ∀ i, B i → C i} {M : ∀ i, Set (C i)} (m : S.Maps θ K L) (hφ : S.IsAlmostHom φ)
    (m' : S.Maps φ L M) : S.Maps (fun i x => φ i (θ i x)) K M := m'.within hφ m

namespace IsApprox

variable (h : S.IsApprox K)
include h

theorem of_hasSmallRange (hf : S.HasSmallRange f) : S.Within f K :=
  ⟨fun i _ => (h.nonempty i).some, hf.close (hasSmallRange_const _), fun i _ => (h.nonempty i).some_mem⟩

theorem zero : S.Within (fun i (_ : Ω i) => 0) K := h.of_hasSmallRange (hasSmallRange_const _)

theorem sub : S.Within f K → S.Within g K → S.Within (fun i x => f i x - g i x) K
  | ⟨f, c, mem⟩, ⟨g, d, mem'⟩ =>
    (c.sub d).within (h.within_sub.comp fun i x => (⟨f i x, mem i x⟩, ⟨g i x, mem' i x⟩))

theorem neg (hf : S.Within f K) : S.Within (fun i x => -f i x) K := by simpa using h.sub h.zero hf

theorem add (hf : S.Within f K) (hg : S.Within g K) : S.Within (fun i x => f i x + g i x) K := by
  simpa using h.sub hf (h.neg hg)

theorem of_mem_sub (mem : ∀ i x, f i x ∈ K i - K i) : S.Within f K :=
  h.within_sub.of_exists fun i x => let ⟨a, ha, b, hb, e⟩ := mem i x; ⟨(⟨a, ha⟩, ⟨b, hb⟩), e⟩

theorem pull {T : Scale J} {p : J → I} (hp : ∀ {f}, S.Small f → T.Small fun j => f (p j)) :
    T.IsApprox fun j => K (p j) := ⟨fun _ => h.nonempty _, h.within_sub.pull hp⟩

theorem comap (p : J → I) : (S.comap p).IsApprox fun j => K (p j) := h.pull (·.comap p)

end IsApprox

theorem isApprox_of_sub (nonempty : ∀ i, (K i).Nonempty) (sub : ∀ (Ω : I → Type) (f g : ∀ i, Ω i → A i),
    S.Within f K → S.Within g K → S.Within (fun i x => f i x - g i x) K) : S.IsApprox K :=
  ⟨nonempty, sub _ _ _ (within_of_mem fun _ x => x.1.2) (within_of_mem fun _ x => x.2.2)⟩

theorem IsApprox.congr (h : S.IsApprox K) (le : S.Maps (fun _ x => x) K K') (ge : S.Maps (fun _ x => x) K' K) :
    S.IsApprox K' :=
  isApprox_of_sub (fun i => let ⟨_, _, mem⟩ := le; ⟨_, mem i (h.nonempty i).to_subtype.some⟩) fun _ _ _ hf hg =>
    le.within isAlmostHom_id (h.sub (ge.within isAlmostHom_id hf) (ge.within isAlmostHom_id hg))

theorem isApprox_subgroup (K : ∀ i, AddSubgroup (A i)) : S.IsApprox fun i => (K i : Set (A i)) :=
  ⟨fun _ => ⟨0, zero_mem _⟩, within_of_mem fun _ x => sub_mem x.1.2 x.2.2⟩

theorem isApprox_univ : S.IsApprox fun i => (univ : Set (A i)) := isApprox_subgroup fun _ => ⊤

theorem isApprox_zero : S.IsApprox fun i => ({0} : Set (A i)) := isApprox_subgroup fun _ => ⊥

theorem within_zero : S.Within f (fun _ => {0}) ↔ S.HasSmallRange f :=
  ⟨fun ⟨_, c, mem⟩ => c.fewValues_of_close (fewValues_of_eq_zero mem), isApprox_zero.of_hasSmallRange⟩

theorem IsApprox.maps_zero (h : S.IsApprox L) : S.Maps θ (fun _ => {0}) L := h.of_hasSmallRange ((within_zero.1 within_self).map θ)

theorem within_range {j : ∀ i, α i → A i} :
    S.Within f (fun i => range (j i)) ↔ ∃ a : ∀ i, Ω i → α i, S.Close f fun i x => j i (a i x) := by
  refine ⟨fun ⟨g, c, mem⟩ => ?_, fun ⟨a, c⟩ => ⟨_, c, fun _ _ => ⟨_, rfl⟩⟩⟩
  choose a eq using mem
  exact ⟨a, by simpa only [eq] using c⟩

theorem maps_range {j : ∀ i, α i → A i} : S.Maps θ (fun i => range (j i)) L ↔ S.Within (fun i a => θ i (j i a)) L :=
  ⟨fun h => Within.comp h fun i a => ⟨j i a, a, rfl⟩, fun h => h.of_exists fun i x => x.2.imp fun _ e => by rw [e]⟩

theorem maps_range_range {j : ∀ i, α i → A i} {j' : ∀ i, β i → B i} (u : ∀ i, α i → β i)
    (h : S.Close (fun i a => θ i (j i a)) fun i a => j' i (u i a)) :
    S.Maps θ (fun i => range (j i)) fun i => range (j' i) := maps_range.2 (within_range.2 ⟨u, h⟩)

theorem maps_image : S.Maps θ K fun i => θ i '' K i := maps_of_mem fun _ _ => mem_image_of_mem _

theorem IsAlmostHom.within_image (hθ : S.IsAlmostHom θ) {f : ∀ i, Ω i → B i} :
    S.Within f (fun i => θ i '' K i) ↔ ∃ a, S.Within a K ∧ S.Close f fun i x => θ i (a i x) := by
  refine ⟨fun ⟨g, c, mem⟩ => ?_, fun ⟨a, h, c⟩ => c.within (maps_image.within hθ h)⟩
  choose a mem eq using mem
  exact ⟨a, within_of_mem mem, by simpa only [eq] using c⟩

theorem IsApprox.image (h : S.IsApprox K) (hθ : S.IsAlmostHom θ) : S.IsApprox fun i => θ i '' K i :=
  isApprox_of_sub (fun i => (h.nonempty i).image _) fun _ _ _ => by
    simp only [hθ.within_image]
    exact fun ⟨a, ha, c⟩ ⟨b, hb, d⟩ => ⟨_, h.sub ha hb, (c.sub d).trans (hθ.map_sub a b).symm⟩

theorem IsAlmostHom.isApprox_range (hθ : S.IsAlmostHom θ) : S.IsApprox fun i => range (θ i) := by
  simpa using isApprox_univ.image hθ

theorem within_prod {f : ∀ i, Ω i → A i × B i} :
    S.Within f (fun i => K i ×ˢ L i) ↔ S.Within (fun i x => (f i x).1) K ∧ S.Within (fun i x => (f i x).2) L :=
  ⟨fun ⟨_, c, mem⟩ => ⟨⟨_, isAlmostHom_fst.close c, fun i x => (mem i x).1⟩, _, isAlmostHom_snd.close c,
    fun i x => (mem i x).2⟩, fun ⟨⟨_, c, mem⟩, _, d, mem'⟩ => ⟨_, c.prod d, fun i x => ⟨mem i x, mem' i x⟩⟩⟩

theorem IsApprox.prod (h : S.IsApprox K) (k : S.IsApprox L) : S.IsApprox fun i => K i ×ˢ L i :=
  isApprox_of_sub (fun i => (h.nonempty i).prod (k.nonempty i)) fun _ _ _ => by
    simp only [within_prod]
    exact fun hf hg => ⟨h.sub hf.1 hg.1, k.sub hf.2 hg.2⟩

theorem IsApprox.sum (h : S.IsApprox K) (k : S.IsApprox K') : S.IsApprox fun i => K i + K' i := by
  simpa using (h.prod k).image (isAlmostHom_fst.add isAlmostHom_snd)

theorem within_sum : S.Within f (fun i => K i + K' i) ↔
    ∃ a, S.Within a K ∧ S.Within (fun i x => f i x - a i x) K' := by
  refine ⟨fun ⟨g, c, mem⟩ => ?_, fun ⟨a, ⟨_, c, mem⟩, _, d, mem'⟩ =>
    ⟨_, by simpa using c.add d, fun i x => add_mem_add (mem i x) (mem' i x)⟩⟩
  choose a ha b hb eq using mem
  exact ⟨a, within_of_mem ha, b, c.of_sub fun i x => by simp only [← eq, sub_sub], hb⟩

theorem IsAlmostHom.within_preimage (hθ : S.IsAlmostHom θ) (h : S.IsApprox L) :
    S.Within f (fun i => almostPreimage (θ i) (L i)) ↔ S.Within (fun i x => θ i (f i x)) L := by
  refine ⟨fun ⟨g, c, mem⟩ => ?_, fun ⟨g, c, mem⟩ => ?_⟩
  · choose a b mem eq using mem
    exact (hθ.close c).within (by simpa only [eq] using (hθ.map_sub a b).within (h.of_mem_sub mem))
  · let e i x := θ i (f i x) - g i x
    let u i x := rangeSplitting (e i) ⟨e i x, x, rfl⟩
    have few : S.HasSmallRange u := c.few.of_factors fun i x y h => congrArg (rangeSplitting (e i)) (Subtype.ext h)
    refine ⟨fun i x => f i x - f i (u i x), ⟨by simpa using few.map f⟩, fun i x =>
      ⟨_, _, ⟨_, mem i x, _, mem i (u i x), ?_⟩, rfl⟩⟩
    exact (sub_eq_sub_iff_sub_eq_sub.1 (apply_rangeSplitting (e i) ⟨e i x, x, rfl⟩).symm).symm

theorem IsApprox.preimage (h : S.IsApprox L) (hθ : S.IsAlmostHom θ) :
    S.IsApprox fun i => almostPreimage (θ i) (L i) :=
  isApprox_of_sub (fun i => ⟨_, 0, 0, by simpa using (h.nonempty i).zero_mem_sub, rfl⟩) fun _ _ _ => by
    simp only [hθ.within_preimage h]
    exact fun hf hg => (hθ.map_sub _ _).within (h.sub hf hg)

theorem IsAlmostHom.within_ker (h : S.IsAlmostHom κ) :
    S.Within f (fun i => almostKer (κ i)) ↔ S.HasSmallRange fun i x => κ i (f i x) := by
  simpa [almostPreimage, almostKer, sub_eq_zero, within_zero] using h.within_preimage (f := f) isApprox_zero

theorem IsAlmostHom.isApprox_ker (h : S.IsAlmostHom κ) : S.IsApprox fun i => almostKer (κ i) := by
  simpa [almostPreimage, almostKer, sub_eq_zero] using isApprox_zero.preimage h

theorem within_ker_hom (κ : ∀ i, A i →+ B i) : S.Within f (fun i => (κ i).ker) ↔ S.HasSmallRange fun i x => κ i (f i x) := by
  simpa only [almostKer_hom] using (isAlmostHom (S := S) κ).within_ker (f := f)

theorem maps_ker_ker {D : I → Type} [∀ i, AddCommGroup (D i)] {κ : ∀ i, A i → C i} {κ' : ∀ i, B i → D i}
    (h : S.IsAlmostHom κ) (h' : S.IsAlmostHom κ') (u : ∀ i, C i → D i)
    (c : S.Close (fun i x => κ' i (θ i x)) fun i x => u i (κ i x)) :
    S.Maps θ (fun i => almostKer (κ i)) fun i => almostKer (κ' i) :=
  h'.within_ker.2 ((c.comp _).fewValues_of_close ((h.within_ker.1 within_self).map u))

theorem IsApprox.within_inter (h : S.IsApprox K) (k : S.IsApprox K') :
    S.Within f (fun i => almostInter (K i) (K' i)) ↔ S.Within f K ∧ S.Within f K' :=
  ((isAlmostHom_id.prod isAlmostHom_id).within_preimage (h.prod k)).trans within_prod

theorem IsApprox.inter (h : S.IsApprox K) (k : S.IsApprox K') : S.IsApprox fun i => almostInter (K i) (K' i) :=
  (h.prod k).preimage (isAlmostHom_id.prod isAlmostHom_id)

theorem Within.logRange_le [∀ i, Finite (A i)] [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] (h : S.Within f K) :
    S.Small fun i => logRange (f i) - log (K i).ncard :=
  let ⟨_, c, mem⟩ := h
  c.symm.determines.logRange_le.mono fun i => by grw [← logRange_le_log_ncard (toFinite _) (mem i)]

end Scale

end FontaineMazurTheory.Fine
