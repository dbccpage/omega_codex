import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.PointClass
import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.Matrices
import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.Defs
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.Main

noncomputable section
namespace RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Spectrum Maass Filter Topology MeasureTheory Set Surf Lin.Sub
open scoped RealInnerProductSpace

variable {K N L M : Ground} {j : K.Hom N} {d : K.Hom L} (A : Mod j d) {g : L.Hom M} {ι : Type} [Finite ι]

def test (X : N.k.Sub ι) (Z : M.k.Sub ι) (t : TypeOverField M.k (ElementIndices N.k)) : ℝ := t ⟨_, .inf (.var (.inr (toFin X))) (.var (.inl (toFin Z)))⟩

theorem Mod.exists_point {X : N.k.Sub ι} {Z : M.k.Sub ι} {E C} {θ : ℝ} (m : MeasurableSet E) (c : IsClosed C) (h : ∀ᵐ t ∂A.law g, t ∈ E → t ∈ C)
    (l : θ * (A.law g).real E < rk (MatrixExtension.map g.emb (A.emb X) ⊓ MatrixExtension.scalar _ Z ⊓ (label A.emb g.emb E).pow ι)) :
    ∃ p : Pair j (g.comp d), p.type ∈ (A.law g).support ∧ p.type ∈ C ∧ θ ≤ rk (p.left.emb X ⊓ p.right.emb Z) := by
  contrapose! l
  cases isEmpty_or_nonempty ι
  · refine (rk_le_card _).trans ?_
    by_cases z : A.law g E = 0; · simp [Measure.real, z]
    obtain ⟨t, s, c⟩ := exists_support c (mt (measure_mono_null_ae h) z)
    obtain ⟨p, rfl, -⟩ := A.exists_pair s
    simpa using mul_nonneg ((rk_nonneg _).trans (l p s c).le) measureReal_nonneg
  have s : Scalars (MatrixExtension.scalar M.k) := ⟨IsRich.out.packings, MatrixExtension.free_scalar⟩
  obtain ⟨Φ, S, p, o, x, z⟩ : ∃ (Φ : K.k.Sub (ι ⊕ Unit)) (S : _), IsPacking Φ ∧ On S Φ ∧ On Sᶜ X ∧ On Sᶜ Z := by
    obtain ⟨S, s, x⟩ := exists_on X; obtain ⟨T, t, z⟩ := exists_on Z; obtain ⟨Φ, p, -⟩ := (rich_top (Ω := K.k)).packings ι
    obtain ⟨k, -, o⟩ := exists_perm_off (X := (⊤ : K.k.Sub ι)) (s.union t) (Class.top _) Φ
    exact ⟨_, _, p.hom (perm k).toHom, o, by sites, by sites⟩
  let X' := pack (j.emb Φ) X; let Z' := pack (g.emb (d.emb Φ)) Z
  have ae := ae_of_support (μ := A.law g) (p := fun t => t ∉ C ∨ test X' Z' t < θ / Nat.card ι) (c.isOpen_compl.union (isOpen_Iio.preimage (continuous_apply _)))
    fun t s => imp_iff_not_or.1 fun c => by
      obtain ⟨q, rfl, -⟩ := A.exists_pair s
      have e : q.left.emb (j.emb Φ) = q.right.emb (g.emb (d.emb Φ)) := congrArg (·.emb Φ) q.comm
      have p' : IsPacking (q.right.emb (g.emb (d.emb Φ))) := p.hom (q.right.comp (g.comp d)).emb.toHom
      refine lt_of_eq_of_lt ?_ (div_lt_div_of_pos_right (l q s c) (mod_cast Nat.card_pos))
      rw [← p'.rk_pack ⟨Sᶜ, Class.inf _ (by simpa) (by simpa), by simpa⟩, p'.packs.pack_inf]
      simp [test, Pair.type, typeOver, Family.type, ← toFin_inf, X', Z', e]
  let E' := E ∩ {t | test X' Z' t ≤ θ / Nat.card ι}
  have m' : MeasurableSet E' := m.inter (measurable_pi_apply _ measurableSet_Iic)
  have same : label A.emb g.emb E' = label A.emb g.emb E := eq_of_le_of_rk_le (Label.mono _ m inter_subset_left) <| by
    rw [Label.rk_eq _ m, Label.rk_eq _ m']
    exact ENNReal.toReal_mono (by simp) (measure_mono_ae (by filter_upwards [h, ae] with t h a m using ⟨m, (a.neg_resolve_left (h m)).le⟩))
  have k := Spectrum.isModule (isModule A.emb g.emb)
  have := spectral.rk_inf_le (ε := θ / Nat.card ι) k member_self (member _ _ X') (k.scalar Z') m' fun Ω _ _ φ r t => by
    obtain ⟨i, a⟩ := exists_fEmb_of_point r _ k.scalar; obtain ⟨σ, b⟩ := exists_fEmb_of_point r _ (member A.emb g.emb)
    refine le_of_eq_of_le (?_ : _ = rk (φ (((MatrixExtension.map g.emb).comp A.emb) (toFin X')) ⊓ φ (MatrixExtension.scalar _ (toFin Z')))) t.2
    rw [← a, ← a, ← b, ← b]; simp [← toFin_inf]
  have f := s.freePacking (Φ := g.emb (d.emb Φ)) (p.hom (g.comp d).emb.toHom)
  have u : On Sᶜ (label A.emb g.emb E) := On.mono (spectral.on_empty k member_self E) (empty_subset _)
  rw [← f.rk_eq ⟨Sᶜ, Class.inf _ (Class.inf _ (by simpa) (by simpa)) (Class.pow _ u), by simpa⟩, f.packs.pack_inf, f.packs.pack_inf, f.pow ⟨S, by simpa, u⟩,
    ← Label.rk_eq _ m, ← same, ← le_div_iff₀' (mod_cast Nat.card_pos), mul_div_right_comm]
  simpa [X', Z', show A.emb (j.emb Φ) = _ from fEmb_congr A.comm Φ] using! this

theorem Mod.inner_eq_zero_of_type_mem_support (cl : SeparablyClosed L.k) {Δ D} (t : IsTrue (Δ + (g.comp d).prim D)) (b : ∀ V, ⟪g.prim V, Δ⟫ = 0) {p : Pair j (g.comp d)}
    (h : p.type ∈ (A.law g).support) (V) : p.inner V Δ = 0 := by
  suffices ∀ V, p.inner V Δ ≤ 0 from (this V).antisymm (by simpa [Pair.inner] using this (-V))
  refine fun V => le_of_forall_gt_imp_ge_of_dense fun ε e => not_lt.1 fun l => ?_
  let F := product j (g.comp d) V Δ
  have near : ∀ᶠ t in comap (below g.emb) (𝓝 (below g.emb p.type)) ⊓ ae (A.law g), ε ≤ F t := mem_iff_ultrafilter.2 fun 𝒰 u => by
    obtain ⟨x, s, t⟩ := exists_limit (u.trans inf_le_right)
    refine t ((continuous_product V Δ).continuousAt.eventually_const_le ?_)
    rwa [A.product_eq V cl Δ s h (tendsto_nhds_unique (((TermValueList.continuous_restrict ..).tendsto x).mono_left t) (tendsto_iff_comap.2 (u.trans inf_le_left))), product_type]
  obtain ⟨_, ⟨U, u, sub⟩, _, ae, near⟩ := eventually_inf.1 near
  obtain ⟨E, n, m, le⟩ := IsMeasurablyGenerated.exists_measurable_subset u
  obtain ⟨δ, d0, small⟩ := exists_between e
  obtain ⟨κ, _, X, Z, Z', c, C, C0, above, R, r, off, zero⟩ := Gauss.exists_separating j K.id t V d0
  obtain ⟨S, s, z⟩ := exists_on Z; obtain ⟨S', s', z'⟩ := exists_on Z'
  let B := label A.emb (.id _) E
  have image : MatrixExtension.map g.emb B = label A.emb g.emb (below g.emb ⁻¹' E) := (congrArg (Label.event · E) (label_image A.emb (.id _) g.emb)).trans (Label.map_apply _ m)
  have rB : rk B = (A.law g).real (below g.emb ⁻¹' E) := by rw [← Label.rk_eq _ (measurable_below _ m), ← image, Emb.rk_eq]
  have pos : 0 < rk B := by rw [Label.rk_eq _ m]; exact ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).1 (A.below_mem h) E n).ne' (by simp)
  obtain ⟨Y, off, y⟩ := exists_spectator (κ := Fin κ) (E := B) g.emb (A.emb X) (spectral.on_empty (Spectrum.isModule (isModule A.emb (.id _))) member_self E) pos
    ((s.union s').union r) subset_union_right (A.emb.on off)
  replace zero := zero (i := d) ⟨M, g, M.id, rfl⟩ (fun V => (congrArg _ (M.id.change.prim_id Δ)).trans (b V)) Y off
  rw [← Lax.map_right] at y; generalize X.right (Fin κ) = X at y above; generalize Y.right (Fin κ) = Y at y zero
  have first : rk (g.emb Y ⊓ (g.comp d).emb Z) = rk (X ⊓ j.emb Z) := by
    have k := Spectrum.isModule (isModule A.emb g.emb)
    have := spectral.tight k member_self (below g.emb ⁻¹' E) (member _ _ (X ⊓ j.emb Z)) ⟨univ, on_univ _, On.mono (spectral.on_empty k member_self _) (by simp)⟩
    rw [← rk_reindex (.prodPUnit _), tens_unit, show Spectral.spec _ _ _ = _ from image.symm, Emb.rk_eq] at this
    rw [y _ (SitedFieldEmbedding.on _ (On.inl (On.inl z))), div_eq_iff pos.ne']
    simpa [show A.emb (j.emb Z) = _ from fEmb_congr A.comm Z] using! this
  obtain ⟨η, η0, tiny⟩ := exists_pos_mul_lt (sub_pos.2 small) C
  obtain ⟨q, -, big, r⟩ := A.exists_point (X := X) (Z := Z') (θ := rk (g.emb Y ⊓ Z') - η) (measurable_below g.emb m) (isClosed_le continuous_const (continuous_product V Δ))
    (mem_of_superset ae fun t a e => near t ⟨sub (le e), a⟩) (by rw [← rB, ← image, ← lt_div_iff₀ pos]; exact (sub_lt_self _ η0).trans_eq (y _ (On.inl (On.inr z'))))
  have second : rk (q.left.emb X ⊓ q.right.emb ((g.comp d).emb Z)) = rk (X ⊓ j.emb Z) := by
    rw [← q.left.emb.rk_eq (X ⊓ _), Hom.map_inf]; exact congrArg (fun f => rk (_ ⊓ f.emb Z)) q.comm.symm
  have a : q.inner V Δ ≤ c + C * (rk (X ⊓ j.emb Z) - _) := second ▸ above q
  have b : c + C * (rk (X ⊓ j.emb Z) - rk (g.emb Y ⊓ Z')) ≤ δ := first ▸ zero
  linarith [mul_le_mul_of_nonneg_left r C0, big.trans (product_type V Δ q).le]

instance : BlindUltrapowerModulePoints where
  out {C M N} τ b I 𝒰 _ A D E X Z θ cl t orth comm l := by
    let B : Mod b (C.diag 𝒰) := ⟨A, comm, fun X g => by simpa only [A.map_perm] using exists_swap (A X) g⟩
    have square : (τ.upow 𝒰).comp (C.diag 𝒰) = (M.diag 𝒰).comp τ := Ground.Hom.ext (by simp)
    obtain ⟨p, s, -, r⟩ := B.exists_point (g := τ.upow 𝒰) (X := X) (Z := udiag 𝒰 M.k Z) (θ := θ) .univ isClosed_univ (by simp) (by simpa using! l)
    refine ⟨p.Ω, p.left, p.right.comp (M.diag 𝒰), p.comm.trans (congrArg p.right.comp square), fun V => ?_, r⟩
    refine .trans (congrArg _ (Ground.Hom.prim_comp ..)) (B.inner_eq_zero_of_type_mem_support (D := E) ?_ ?_ ?_ s V)
    · exact theorem89Closed 𝒰 _ (fun _ => rich_top) _ (FieldUltraproduct.ultra 𝒰 fun _ => C.k) fun _ M g _ _ _ => M.j.range_apply.1 (cl.2 _ M.j ⊤ g.top trivial)
    · rw [square, Ground.Hom.prim_comp, ← map_add, sub_add_cancel]
      exact t.imp fun a n => ⟨(M.diag 𝒰).change.nef n.1, map_neg (M.diag 𝒰).prim D ▸ (M.diag 𝒰).change.nef n.2⟩
    exact Gauss.blind_inner_eq_zero_ultraproduct (g := τ) (D := E) (Δ := D - τ.prim E) (by simpa) 𝒰 (i := fun _ => C.id) (fun _ => ⟨M, τ, M.id, rfl⟩)
      (fun _ V => (congrArg (⟪τ.prim V, ·⟫) (M.id.change.prim_id _)).trans (orth V))
      (C.diag 𝒰).change (τ.upow 𝒰).change (M.diag 𝒰).change

end RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality
