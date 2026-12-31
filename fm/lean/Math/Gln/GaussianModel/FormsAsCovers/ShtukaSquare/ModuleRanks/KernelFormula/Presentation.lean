import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.BoundedPresentation

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Formula.System
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open scoped ENNReal
variable {R 𝔾 ℒ : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] [Preorder ℒ] {X : Set (ℝ × R)} {a d t T T' D τ τ' C : ℝ} {u m e e' k s : R}
  {Ω : ℒ → Type} [∀ l, Fintype (Ω l)] {I : ∀ l, Ω l → Set (ℝ × R)} {Y : Geometry R} (S : System I Y.toSpace)

def len (t : ℝ) : ℝ≥0∞ := Y.G (Y.ideal S.A (S.w + t)) (Y.ideal S.B (S.w + t))

structure Spans (u : R) (T : ℝ) : Prop where
  mem : u ∈ secs Y.toSpace S.A S.w
  pos : 0 < T
  le : S.len T ≤ exc Y.toSpace S.B S.w u T

structure Presents (u : R) (X : Set (ℝ × R)) (T D T' : ℝ) : Prop extends S.Spans u T where
  pos' : 0 < T'
  gens : IsGens X
  takes : Takes Y.toSpace S.w u X S.B
  rel {k : R} : k ∈ sec R D → u * k ∈ secs Y.toSpace S.B (S.w + D) → Y.im k T' ≤ cl Y.toSpace X (D + T')

variable {S}

theorem len_eq : S.len t = Y.G (⨆ l, ⨆ c, Y.im (S.a l c) t) (Y.ideal S.B (S.w + t)) := by
  rw [len, A, ideal_union, Y.G.sup_self, ideal_eq, iSup_range, iSup_sigma]; simp only [add_sub_cancel_left]

theorem spans_iff (mem : u ∈ secs Y.toSpace S.A S.w) :
    S.len T ≤ exc Y.toSpace S.B S.w u T ↔ ∀ m ∈ secs Y.toSpace S.A S.w, Y.G (Y.im m T) (Y.im u T ⊔ Y.ideal S.B (S.w + T)) = 0 := by
  have sub {m} (k : m ∈ secs Y.toSpace S.A S.w) : Y.im m T ≤ cl Y.toSpace S.A (S.w + T) := Y.times_le.2 (k.2 (t := T))
  rw [len, ← Y.G.closure_left, ← cl, ← coker_add _ (sub mem)]
  conv_lhs => rhs; rw [← zero_add (exc ..)]
  rw [ENNReal.add_le_add_iff_right (Y.ne_top (Y.im_le mem.1 T)), nonpos_iff_eq_zero]
  refine ⟨fun z _ k => Y.G.zero_trans (Y.G.eq_zero (sub k)) z, fun z => (Y.G.closure_left ..).trans (Y.G.iSup_eq_zero.2 ?_)⟩
  rintro ⟨p, ⟨i, rfl⟩ | m⟩
  · simpa using z _ (S.a_mem i.1 i.2)
  · exact Y.G.eq_zero (le_sup_of_le_right (le_iSup_of_le (⟨p, m⟩ : S.B) le_rfl))

variable (h : Nice 𝔾 Y C)
include h

theorem Spans.im_le (k : S.Spans u T) (l : T ≤ t) (mem : m ∈ secs Y.toSpace S.A S.w) : Y.im m t ≤ cl Y.toSpace (insert (S.w, u) S.B) (S.w + t) :=
  h.raise (S.gens.insert k.mem.1 S.rat) k.pos l (by rw [le_cl, ideal_insert]; exact (spans_iff k.mem).1 k.le m mem)

theorem Spans.mono (k : S.Spans u T) (l : T ≤ t) : S.Spans u t :=
  ⟨k.mem, k.pos.trans_le l, (spans_iff k.mem).2 fun m mem => by rw [← ideal_insert, ← le_cl]; exact k.im_le h l mem⟩

theorem Spans.lift (k : S.Spans u T) (l : T ≤ a) (mem : m ∈ secs Y.toSpace S.A S.w) (ms : s ∈ sec R a) :
    ∃ L ∈ sec R a, m * s - u * L ∈ secs Y.toSpace S.B (S.w + a) :=
  h.solve S.gens k.mem.1 (e := rfl) <| h.mem_idealSections_of_im_le_cl (S.gens.insert k.mem.1 S.rat) (mul_mem_sec mem.1 ms) fun _ =>
    (Y.im_mul_le m ms _).trans (add_assoc S.w .. ▸ k.im_le h (l.trans (le_add_of_nonneg_right (by positivity))) mem)

theorem Presents.ker_le (p : S.Presents u X T D T') (mem : k ∈ sec R d) (ker : u * k ∈ secs Y.toSpace S.B (S.w + d)) (low : d ≤ D)
    (high : D + T' ≤ d + t) : Y.im k t ≤ cl Y.toSpace X (d + t) := by
  have : Y.im k (D - d + T') ≤ cl Y.toSpace X (d + (D - d + T')) := by
    rw [← add_assoc, add_sub_cancel]
    obtain rfl | l := low.eq_or_lt
    · simpa using p.rel mem ker
    refine le_cl.2 (Y.G.zero_trans (nonpos_iff_eq_zero.1 ((Y.G.map_le (Y.act k) ..).trans (h.hom.generate h.sym h.ample (sub_pos.2 l) p.pos').le)) ?_)
    rw [Submodule.map_iSup, Y.G.iSup_eq_zero]
    exact fun σ => le_cl.1 ((Y.times_mul k σ _).ge.trans (p.rel (sec_mul mem σ.2) (mul_assoc u .. ▸ ideal_sections_mul ker σ.2)))
  exact h.raise p.gens (by linarith [p.pos']) (by linarith) this

theorem exists_presents [Countable ℒ] [IsDirectedOrder ℒ] [Nonempty ℒ] (moves : ∀ g : 𝔾, S.Moves g) (const : e ∈ consts R) (idem : e * e = e)
    (const' : e' ∈ consts R) (idem' : e' * e' = e') (pos : 0 < τ) (pos' : 0 < τ') (le : C * τ ≤ T) (le' : C * τ' ≤ T') (high : T ≤ D + τ')
    (rat : [τ, T, D].Forall (· ∈ rationalSubring)) (count : S.len τ < Y.G (Y.im e τ) ⊥) (count' : Y.G (Y.im e (D + τ')) ⊥ < Y.G (Y.im e' τ') ⊥ + S.len (D + τ')) :
    ∃ E ∈ sec R D, E * e' = E ∧ ∀ g : 𝔾, ∃ u, S.Presents u {(D, g • E), (0, 1 - e)} T D T' := by
  obtain ⟨rτ, rT, rD⟩ := rat
  have hom : Partners 𝔾 Y.toSpace S.A S.B S.w := fun g _ _ _ m x t r =>
    ((moves g).partner h m x t r).imp fun _ k => ⟨k.1, k.2.1, (coker_le_iff m.1 k.1.1).1 k.2.2⟩
  have ce := sub_mem (one_mem _) const
  have g₀ := IsGens.single (const_mem ce) (zero_mem _)
  let P := {p : R × R // p.2 ∈ sec R D ∧ p.2 * e' = p.2 ∧ S.Spans p.1 T ∧ p.1 * p.2 ∈ secs Y.toSpace S.B (S.w + D) ∧ p.1 * (1 - e) ∈ secs Y.toSpace S.B S.w}
  let ℓ (p : P) := exc Y.toSpace {(0, 1 - e)} D p.1.2 T'
  have : Nonempty P := by
    obtain ⟨u, mem, source, gen⟩ := h.exists_generator hom S.isGens S.gens const idem pos le rτ rT count
    exact ⟨(u, 0), zero_mem _, zero_mul _, ⟨mem, (mul_pos h.pos pos).trans_le le, (spans_iff mem).2 gen⟩, by simp, source⟩
  have fix (g : 𝔾) : mv g {((0 : ℝ), 1 - e)} = {(0, 1 - e)} := by rw [mv, Set.image_singleton, h.sym.const g ce]
  have move (g : 𝔾) : ∀ p : P, ∃ q : P, q.1.2 = g • p.1.2 ∧ ℓ q = ℓ p := fun ⟨(u, E), mem, source, spans, ker, ker'⟩ => by
    obtain ⟨u', mu', takes, long⟩ := hom g spans.mem (g₀.insert mem rD) (.pair spans.mem.1 ker ker') rT
    rw [mv_pair, h.sym.const g ce] at takes
    exact ⟨⟨(u', g • E), h.sym.sec g mem, by rw [← h.sym.const g const', ← smul_mul', source], ⟨mu', spans.pos, spans.le.trans long⟩,
      takes.apply (.inl rfl) (h.sym.sec g mem), takes.apply (.inr rfl) (const_mem ce)⟩, rfl, by simpa only [fix] using h.im_smul g g₀ mem T'⟩
  obtain ⟨p, best⟩ := h.exists_best (P := P) g₀ (·.1.2) (·.2.1) (fun x => by
    choose mem source spans ker ker' using fun n => (x n).2
    filter_upwards [Y.lim_sec mem, lim_mul_const Y (x · |>.1.2) e', h.closed S.isGens (spans · |>.mem), h.closed S.gens ker, h.closed S.gens ker',
      lim_mul_const Y (x · |>.1.1) (1 - e), Y.lim_mul (x · |>.1.1) (x · |>.1.2), h.lim_coker S.gens tendsto_const_nhds fun n =>
        (coker_le_iff (spans 0).mem.1 (spans n).mem.1).2 (((Y.G.mono_left (Y.times_le.2 ((spans 0).mem.2 (t := T)))).trans (Y.G.closure_left ..).le).trans (spans n).le)]
      with L a b c d f i j k
    exact ⟨⟨(_, _), a, by simpa only [source] using b.symm, ⟨c, (spans 0).pos, (spans 0).le.trans ((coker_le_iff (spans 0).mem.1 c.1).1 k)⟩, j ▸ d, i ▸ f⟩, rfl⟩) T'
  refine ⟨_, p.2.1, p.2.2.1, fun g => ?_⟩
  obtain ⟨q, eq, same⟩ := move g p
  replace best (p) : ℓ p ≤ ℓ q := (best p).trans same.ge
  rw [← eq]; clear eq same p
  obtain ⟨mem, source, spans, ker, ker'⟩ := id q.2
  have takes := Takes.pair spans.mem.1 ker ker'
  refine ⟨_, spans, (mul_pos h.pos pos').trans_le le', g₀.insert mem rD, takes, fun {k} mk rel => ?_⟩
  rw [le_cl, ideal_insert]
  refine h.generates g₀ mem const' idem' pos' le' (lt_of_add_lt_add_right (count'.trans_le' ?_)) fun σ sσ null g γ cγ => ?_
  · grw [(spans.mono h high).le, exc, exc, ← G_cl (I := S.B), add_comm]
    refine (add_le_add ((Y.G.map_left ..).trans_le (Y.G.anti_right (Y := (cl Y.toSpace S.B (S.w + (D + τ'))).comap (Y.act q.1.1))
      (ideal_insert.ge.trans fun ξ x => takes.smul (Y.G.le_closure _ x)))) le_rfl).trans
      ((coker_add _ (Y.im_le mem τ') _).trans_le ((Y.G.anti_right fun ξ x => ?_).trans ((Y.G.self_inf ..).trans (Y.G.map_bot ..).symm).le))
    exact mem_iSup_of_mem ⟨_, rfl⟩ ⟨ξ, by simpa using x.1, by simpa [sub_smul] using x.2⟩
  obtain ⟨⟨⟨u', _⟩, mem', source', spans', k₁, k₂⟩, rfl, same⟩ := move g q
  obtain ⟨E, pair, pass, a, b, c, pu, pu'⟩ := exists_pair' (S.isGens.union g₀) [q.1.2, g • q.1.2, k * γ * e', q.1.1, u']
  have passB (p) (m : p ∈ S.B) := pass p (.inl (.inr m))
  refine gain_eq_zero (exc_tri pair g₀ (pass · <| .inr ·) a b c (by simpa using Y.im_le (h.sym.sec g sσ) (T' - τ')) ?_) (Y.ne_top (Y.im_le mem T')) same.ge <|
    best ⟨(tri E q.1.1 u' 0, tri E q.1.2 (g • q.1.2) (k * γ * e')), tri_sec pair mem mem' (mul_const_mem (mul_const_mem mk cγ) const'), ?_,
      ⟨tri_mem pair S.isGens (pass · <| .inl ·) spans.mem spans'.mem (zero_mem _), spans.pos, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨ξ, x, rfl⟩
    simpa only [fix, smul_mul', mul_smul, DistribSMul.toLinearMap_apply] using idealSections_smul (D := D + T') (h.smul_mem_idealSections g g₀ null) x
  · dsimp only at source' ⊢; rw [tri_mul, source, source', mul_assoc _ e', idem']
  · refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 (le_trans ?_ (exc_tri pair S.gens passB pu pu' (by simp [Passes]) bot_le (by simp)))
    exact (two_mul _).trans_le (add_le_add (spans.le.trans le_self_add) spans'.le)
  · rw [tri_tri pair pu pu', ← mul_assoc, ← mul_assoc]
    exact tri_mem pair S.gens passB ker k₁ (ideal_sections_mul (ideal_sections_mul rel (const_mem cγ) rfl) (const_mem const'))
  · rw [tri_mul]; exact tri_mem pair S.gens passB ker' k₂ (by simp)

end FormsAsCovers.Blur.ModuleRanks.Formula.System
