import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.Main
import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.LimitField.Defs
import Gln.GaussianModel.FormsAsCovers.RankModules.Galois.Descent

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)
open Filter Topology
open GaussianFoundations.Galois (Action)

section
variable {k Ω N : Lin} [Tensor k] [Complete k] [Products k] [Tensor Ω] [Complete Ω] [Products Ω] [Sited N] {G : Type} [Group G] [TopologicalSpace G]
  {ι : Type} {ρ : Action G Ω} {j : SitedFieldEmbedding k Ω} {i : SitedFieldEmbedding Ω N} {Δ : Set G} {X Y : Ω.Sub Unit}

def IsMean (ρ : Action G Ω) (Δ : Set G) (S : Set Site) (Y X : Ω.Sub Unit) : Prop :=
  ∃ (T : Set Site) (s : ℕ → Finset G) (e : ℕ → G → Op Ω), S ⊆ T ∧ On T Y ∧ (∀ n, ↑(s n) ⊆ Δ ∧ IsWeights T (s n) (e n)) ∧
    Tendsto (fun n => mean (s n) (e n) (ρ · Y)) atTop (𝓝 X)

theorem Kron.isWild_emb {M : Kron Ω ι} : M.IsWild i (i Y) ↔
    ∃ T : Set Site, T.Countable ∧ Disjoint (M.sites ∪ M.spare) T ∧ On (M.sites ∪ T) Y ∧ ∀ a ∈ off M.ring T, Keeps a Y := by
  simp [IsWild, Keeps, img_map]

theorem IsMean.isWild {M : Kron k ι} (h : IsMean ρ Δ (M.sites ∪ M.spare) Y X) (fixed : ρ.fixed = j.range) (y : (M.extend j).IsWild i (i Y)) :
    (M.extend j).IsWild i (i X) := by
  obtain ⟨S, s, e, big, -, w, lim⟩ := h
  obtain ⟨T, c, d, o : On (M.sites ∪ T) Y, keeps⟩ := Kron.isWild_emb.1 y
  obtain ⟨W, out, cW, l⟩ := (lies_pi.2 fun p : Σ n, s n => (w p.1).2.lies p.2).exists_countable
  have ring g : (M.extend j).ring ≤ (M.extend j).ring.comap (up (ρ g)).toRingHom := Subring.closure_le.2 fun a m => Subring.subset_closure <|
    m.imp (fun ⟨b, m, q⟩ => ⟨b, m, q ▸ Op.graph_inj.1 (by simpa using (ρ.fixed_apply.1 (show ρ.fixed (j b.graph) by simp [fixed]) g).symm)⟩)
      (up (ρ g)).lies_iff.2
  refine Kron.isWild_emb.2 ⟨T ∪ W, c.union cW, d.union_right (Set.subset_compl_iff_disjoint_left.1 out |>.mono_left big),
    (On.closed (M.sites ∪ _) _).mem_of_tendsto lim <| .of_forall fun n => (On _).finsetSup fun g m => ?_,
    fun a m => le_of_tendsto_of_tendsto' (tendsto_img tendsto_const_nhds lim).1 lim fun n => ?_⟩
  · have : On (M.sites ∪ (T ∪ W)) (e n g).graph := Op.lies_iff.1 ((l.apply ⟨n, g, m⟩).mono (by grind))
    have : On (M.sites ∪ (T ∪ W)) (ρ g Y) := by simpa using On.mono o (by grind)
    unfold img; in_class
  · refine (img_finsetSup a).trans_le (Finset.sup_mono_fun fun g x => ?_)
    rw [← img_mul, ← ((l.apply ⟨n, g, x⟩).apart m.2 (by grind)).commute.eq, img_mul]
    have q : up (ρ g) (up (ρ g⁻¹) a) = a := Op.graph_inj.1 (by simp)
    exact img_mono (q ▸ (keeps (up (ρ g⁻¹) a) ⟨ring _ m.1, (up _).lies_iff.2 (m.2.mono (by grind))⟩).up (ρ g))

end

theorem algebraic_pieces (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (ι : Type) [Fintype ι] {C η : ℝ} (cp : 0 ≤ C) (pos : 0 < η) :
    ∃ γ₀ > 0, ∀ ζ ≥ 0, ∃ c, ∀ γ ≤ γ₀, ∀ {k Ω N : Lin} [Tensor k] [Complete k] [Products k] [Tensor Ω] [Complete Ω] [Products Ω] [Sited N] (_ : Emb k₀ k)
      (j : SitedFieldEmbedding k Ω) (i : SitedFieldEmbedding Ω N) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (ρ : Action G Ω) {Δ : Set G},
      SeparablyClosed Ω → ρ.fixed = j.range → Dense Δ → i.range.Swaps ⊤ → Acts i →
      ∀ (M : Kron k ι) {d : Op k} {t : N.Sub Unit → N.Sub Unit → ℝ} {τ : Ω.Sub Unit → ℝ} {α β : ℝ},
      d ∈ M.ring → Lies (M.sites ∪ M.spare) d → d * d = 0 → M.growth j ⊤ ≤ γ →
      (∀ X, M.Rational X → -γ ≤ M.growth j (j X) ∧ irregularity d ⊥ X ≤ C * (M.growth j (j X) + γ)) →
      (M.extend j).HasStableTests i (up j d) t γ η α → 0 ≤ α → 0 ≤ β →
      (∀ Y, (M.extend j).Twin c ζ Y → (M.extend j).IsWild i (i Y) → M.growth j Y ≤ γ → irregularity (up j d) ⊥ Y ≤ 2 * C * γ →
        (∀ Z Z', M.IsPiece (i Y) Z Z' → τ Y * (rk Z' - rk Z) ≤ t (i Y ⊓ Z) (i Y ⊓ Z')) ∧ ∀ X, IsMean ρ Δ (M.sites ∪ M.spare) Y X → τ X ≤ τ Y + α) →
      (∀ X, M.Twin c ζ X → (M.extend j).IsWild i (i (j X)) → M.growth j (j X) ≤ γ → -β ≤ M.growth j (j X) + τ (j X)) →
      ∀ P, (M.extend j).IsWild i P → -β - 2 * α - ζ ≤ (M.extend j).growth i P + t ⊥ P := by
  obtain ⟨γ₀, p, H⟩ := twin_pieces k₀ ι cp pos
  refine ⟨γ₀, p, fun ζ zp => (H ζ zp).imp fun depth H γ le => ?_⟩
  introv em _ _ closed fixed dense swaps acts mem lies sq top pure robust ap bp same low wild
  have eq Y : (M.extend j).growth i (i Y) = M.growth j Y := by simp only [Kron.growth, img_map, Emb.rk_eq]; rfl
  have mean {Y ζ} (zp : 0 ≤ ζ) (h : (M.extend j).Twin depth ζ Y) : ∃ X, M.Twin depth ζ X ∧ IsMean ρ Δ (M.sites ∪ M.spare) Y (j X) ∧ M.growth j (j X) = M.growth j Y ∧
      irregularity d ⊥ X = irregularity (up j d) ⊥ Y := by
    obtain ⟨S, c, o⟩ := Sited.exists_fixed Y
    obtain ⟨X, s, e, x, w, lim, r⟩ := Kron.Twin.exists_mean ρ j h zp fixed dense ((M.countable.union M.spare_countable).union c)
    refine ⟨X, x, ⟨_, s, e, Set.subset_union_left, ⟨S, Set.subset_union_right, c, o⟩, w, lim⟩, ?_, ?_⟩
    · simp only [Kron.growth, img_map, Emb.rk_eq, (r _ (Lies.mono M.p_mem.2 (by grind))).1, (r _ (Lies.mono M.q_mem.2 (by grind))).1]; rfl
    · simpa [irregularity, (r d (lies.mono Set.subset_union_left)).1] using (r 1 (lying (Op k) _).one_mem).1
  have pure' Y (h : (M.extend j).Rational Y) : -γ ≤ M.growth j Y ∧ irregularity (up j d) ⊥ Y ≤ C * (M.growth j Y + γ) := by
    obtain ⟨X, x, -, a, b⟩ := mean le_rfl ⟨fun _ => h, by simp⟩
    rw [← a, ← b]; exact pure X (x.1 rfl)
  have reg {Y} (w : (M.extend j).IsWild i (i Y)) : irregularity (up j d) ⊥ Y ≤ C * (M.growth j Y + γ) := by
    have e Y : (M.extend j).tilt (.id Ω) Y = M.growth j Y := ((M.extend j).tilt_eq_growth' i (.id Ω) Y).trans (eq Y)
    simpa [e, up] using (Kron.isWild_emb (i := .id Ω) |>.2 (Kron.isWild_emb.1 w)).irregularity_le (C := C) (γ := γ)
      (Subring.subset_closure (.inl ⟨d, mem, rfl⟩)) ((up j).lies_iff.2 lies) fun Y h => e _ ▸ (pure' Y h).2
  have := H (j.toEmb.comp em) i closed acts swaps (M.extend j) (β := β + α) (Subring.subset_closure (.inl ⟨d, mem, rfl⟩)) ((up j).lies_iff.2 lies)
    (by rw [← map_mul, sq, map_zero]) (by simpa using (eq ⊤).trans_le (top.trans le)) (fun Y h => by grw [eq, ← le]; exact pure' Y h)
    { robust with bound x z := (robust.bound x z).trans (mul_le_mul_of_nonneg_right le (sub_nonneg.2 (rk_mono z.1))) }
    ap (add_nonneg bp ap) (fun Y Z Z' h w _ z => by
      have size := sub_nonneg.2 (rk_mono z.1)
      rw [eq]
      obtain l | l := le_total γ (M.growth j Y)
      · linarith [(abs_le.1 (robust.bound w z)).1, mul_nonneg (show 0 ≤ M.growth j Y + (β + α) - γ by linarith) size]
      obtain ⟨X, x, m, a, -⟩ := mean zp h
      obtain ⟨u, v⟩ := same Y h w l (by linear_combination reg w + C * l)
      have n : 0 ≤ M.growth j Y + (β + α) + τ Y := by linarith [v _ m, low X x (m.isWild fixed w) (a ▸ l)]
      linarith [u Z Z' z, mul_nonneg n size]) P wild
  linarith

end FormsAsCovers.Labels
