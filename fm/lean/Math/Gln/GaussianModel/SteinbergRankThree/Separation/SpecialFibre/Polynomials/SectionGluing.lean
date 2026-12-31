import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Functions

namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable [Datum] {K : Lin} [Tensor K] [Complete K] [IsRich K] {𝒥 : Jets K} {U V : Set Addr} {s w η α : ℝ} {A : Addr → K.Sub Unit} {S T : Set Site}

theorem exists_pieces (c : IsCompact (closure U)) (v : V ∈ 𝓝 0) : ∃ (n : ℕ) (c : Fin n → Set Addr) (u : Fin n → Addr),
    (⋃ p, c p) = U ∧ Pairwise (fun p q => Disjoint (c p) (c q)) ∧ ∀ p, u p ∈ c p ∧ ∀ x ∈ c p, c p ⊆ about V x := by
  obtain ⟨W, o, z, w⟩ : ∃ W : Set Addr, IsOpen W ∧ 0 ∈ W ∧ ∀ x ∈ W, ∀ y ∈ W, x - y ∈ V :=
    let ⟨W, a, b⟩ := exists_nhds_half_neg v
    ⟨interior W, isOpen_interior, mem_interior_iff_mem_nhds.2 a, fun x m y n => b x (interior_subset m) y (interior_subset n)⟩
  obtain ⟨F, h⟩ := c.elim_finite_subcover (about W) (fun _ => o.preimage (by fun_prop)) fun x _ => Set.mem_iUnion.2 ⟨x, by simpa⟩
  have (x : U) : ∃ y : F, x.1 - y ∈ W := by simpa using h (subset_closure x.2)
  choose f m using this
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range f)
  choose u k using fun p => (e.symm p).2
  refine ⟨n, fun p => {x | ∃ h : x ∈ U, f ⟨x, h⟩ = e.symm p}, (u ·), Set.ext fun x => ?_, fun p q d => ?_, fun p => ⟨⟨_, k p⟩, ?_⟩⟩
  · exact Set.mem_iUnion.trans ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨e ⟨_, ⟨x, h⟩, rfl⟩, h, by simp⟩⟩
  · exact Set.disjoint_left.2 fun _ ⟨_, a⟩ ⟨_, b⟩ => d (e.symm.injective (Subtype.ext (a.symm.trans b)))
  · rintro x ⟨hx, a⟩ y ⟨hy, b⟩
    simpa [a, b] using w _ (m ⟨y, hy⟩) _ (m ⟨x, hx⟩)

theorem Jets.IsFunction.exists_glue (h : 𝒥.IsFunction w s V η A) (cut : 𝒥.HasCutoffs) (hw : 0 < w) (hs : 0 < s) (hα : α ∈ Set.Icc 0 1)
    (cS : S.Countable) (a : ∀ u, On S (A u)) (d : Disjoint S 𝒥.sites) (cT : T.Countable) {P : Type} [Fintype P] {c : P → Set Addr} {u : P → Addr}
    (dis : Pairwise fun p q => Disjoint (c p) (c q)) (near : ∀ p, c p ⊆ about V (u p)) :
    ∃ (F : Set Site) (M : K.Map Unit Unit) (X : K.Sub Unit), F.Countable ∧ Disjoint F (T ∪ 𝒥.sites) ∧ (On (S ∪ F ∪ 𝒥.sites)).HasMap M ∧
      On (S ∪ F) X ∧ rk X = α ∧ 𝒥.IsSection (2 * w) s V A M ∧ ∀ p, ∃ X' ≤ X, ∃ Y : K.Sub Unit, On (S ∪ F) X' ∧ On (S ∪ F) Y ∧
        min α (rk (A (u p)) - η) ≤ rk X' ∧ rk X' + rk Y = 1 ∧ ∀ t, ∀ x ∈ X', x ∈ 𝒥.sub (c p) t → M x ∈ Y → x = 0 := by
  classical
  obtain ⟨R, e⟩ : ∃ R, R = T \ S ∪ 𝒥.sites := ⟨_, rfl⟩
  have cR : R.Countable := e ▸ (cT.mono Set.sdiff_subset).union 𝒥.countable
  have const {N : K.Map Unit Unit} (o : (On Rᶜ).HasMap N) : 𝒥.IsPoly 0 N := isPoly_const (On.mono o (by grind))
  obtain ⟨X, -, x, r⟩ := exists_le_off (K := K) cR (Class.top _) hα.1 (by simpa using hα.2)
  have fresh (p) : ∃ B M, rk (A (u p)) ≤ rk B + η ∧ On Rᶜ B ∧ (On (Rᶜ ∪ 𝒥.sites)).HasMap M ∧ 𝒥.IsSection w s V A M ∧
      𝒥.Takes (M - 1) (about V (u p)) s B ⊥ := by
    obtain ⟨B, -, r, b, M, m, t⟩ := h (u p)
    obtain ⟨g, f, o, o'⟩ := exists_freshPerm (cS.union 𝒥.countable) ((eventually_on_off _ cT B).and (eventually_on_off _ cT M.graph))
    have f' (s) (m : s ∈ 𝒥.sites) := f s (.inr m)
    exact ⟨perm g B, (perm g).onMap M, by simpa, On.mono (On.inter o (on_compl_copy b f')) (by grind), hasMap_onMap (On.mono o' (by grind)),
      by simpa only [On.fixed (On.inl (a _)) f] using m.copy f', by simpa using t.copy f'⟩
  choose B M rB b oM sec one using fresh
  choose X' le θ ψ x' oθ oψ r' range back using fun p => exists_source cR x (b p)
  obtain ⟨s', pos, cut⟩ := cut w hw
  choose f of poly inside outside using fun p => cut (c p)
  have total : 𝒥.IsSection (2 * w) s V A (∑ p, M p * f p * θ p) :=
    .sum fun p _ => two_mul w ▸ ((sec p).mul (poly p)).mul_const (On.mono (oθ p) (by grind))
  have o : (On (Rᶜ ∪ 𝒥.sites)).HasMap (∑ p, M p * f p * θ p) := .sum fun p _ => ((oM p).comp (On.inr (of p))).comp (On.inl (oθ p))
  obtain ⟨G, cG, gM, gX, gp⟩ := Site.exists_large ((eventually_on (∑ p, M p * f p * θ p).graph).and ((eventually_on X).and
    (eventually_all.2 fun p => (eventually_on (X' p)).and (eventually_on (ψ p).ker))))
  have k {Y : K.Sub Unit} (g : On G Y) (o : On Rᶜ Y) : On (S ∪ G \ (T ∪ 𝒥.sites)) Y := On.mono (On.inter g o) (by grind)
  refine ⟨_, _, X, cG.mono Set.sdiff_subset, Set.disjoint_sdiff_left, On.mono (On.inter gM o) (by subst e; intro x; simp; tauto), k gX x, r, total, fun p =>
    ⟨X' p, le p, (ψ p).ker, k (gp p).1 (x' p), k (gp p).2 ((oψ p).preimage (Class.bot _)), ?_, ?_, fun t v m j z => ?_⟩⟩
  · rw [r', r]; gcongr; linarith [rB p]
  · simpa [range, add_comm] using (ψ p).rk_ker_add_range
  have kill {w N N' Y} (n : 𝒥.IsPoly w N) (t : 𝒥.Takes N' (c p) (min s s') Y ⊥) : 𝒥.Takes (N * N') (c p) (min s s') Y ⊥ :=
    (n.takes (X := ⊥) (by simp)).mul n t
  have first {N Y} (q) (t : 𝒥.Takes N (c p) (min s s') Y ⊥) (l : ∀ v ∈ X' p, θ q v ∈ Y) := t.mul_const (On.mono (oθ q) (by grind)) l
  have each (q) : 𝒥.Takes (M q * f q * θ q - if q = p then θ q else 0) (c p) (min s s') (X' p) ⊥ := by
    split_ifs with n
    · subst n
      convert (kill (sec q).poly (first q ((inside q).mono le_rfl (min_le_right ..) le_rfl le_rfl) (by simp))).add
        (first q ((one q).mono (near q) (min_le_left ..) le_rfl le_rfl) fun v m => (back q v m).1) using 1
      noncomm_ring
    · simpa [mul_assoc] using kill (sec q).poly (first q ((outside q).mono (dis n).subset_compl_left (min_le_right ..) le_rfl le_rfl) (by simp))
  refine Takes.eq_zero (M := ψ p * ∑ p, M p * f p * θ p) ((kill (const (oψ p)) (.sum (F := .univ) fun q _ => each q)).congr fun v m => ?_)
    (lt_min hs pos) m j (by simpa using z)
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp [(back p v m).2]

end SteinbergRankThree.Separation
