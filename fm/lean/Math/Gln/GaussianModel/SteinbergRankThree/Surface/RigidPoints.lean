import Gln.GaussianModel.SteinbergRankThree.Surface.RigidPoints.FixedLocusQuotients
import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField.Embedding
noncomputable section
namespace SteinbergRankThree.Surface.Ground.Hom
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology Rigidity Generation

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P']
  {S : Surface Ω G P} {S' : Surface Ω' G P'} {F : S.Ground} {F' : S'.Ground} {τ : Scaling G} (f : F.Hom F' τ) {γ : G} {x : P} {x' : P'}

theorem tendsto_frame₂ : Tendsto f.frame (late F) (late F') := fun _ ⟨w, Z, c, h⟩ =>
  ⟨w / τ.scale, Z, c, fun _ m a b => h _ (f.mem m) (f.width_eq m ▸ (div_le_iff₀' τ.scale_pos).1 a) (f.sites_eq m ▸ b)⟩

theorem law_of_fits (h : ∀ T ∈ F.frames, ∀ ψ, S.Fits T ψ → S'.Fits (f.frame T) (τ.app ψ) →
    F.const (T.K x ψ) ∧ f.emb (T.K x ψ) = (f.frame T).K x' (τ.app ψ)) :
    F.Rational x ∧ ∀ T ∈ F.frames, ∀ ψ, f.emb (T.K x ψ) = (f.frame T).K x' (τ.app ψ) := by
  have n : τ.aut ⁻¹' S'.nhd ∈ 𝓝 1 := (map_continuous τ.aut).tendsto' 1 1 (map_one _) S'.nhd_mem
  have r : F.Rational x := fun T => (stable_mem le_rfl x).kernel (F := F) (F' := F) ⟨le_rfl, le_rfl⟩ n S'.bound
    fun W w ψ a b c => (h W w ψ a (f.fits_frame w b c)).1
  refine ⟨r, fun T m ψ => ?_⟩
  refine profile_induction (p := fun ψ => f.emb (T.K x ψ) = (f.frame T).K x' (τ.app ψ)) (U := ⊥)
    ((nhdsSet_singleton (x := (1 : G))).le (inter_mem S.nhd_mem n)) (fun ψ φ a b => ?_) (fun g ψ _ small _ => ?_) Level.bot_fixes
  · rw [τ.app_sup, Frame.K_sup, Frame.K_sup, ← a, ← b]; exact f.emb.map_inf (r T m _) (r T m _)
  rw [τ.app_translate, ← Frame.translate_K, ← Frame.translate_K, ← f.frame_translate m]
  have m := F.translate_mem m g
  generalize T.translate g = T at m
  rw [Set.subset_inter_iff] at small
  obtain ⟨W, w, fits, wide, d⟩ := F.exists_fits_off T.countable small.1 (S'.bound * ψ.peak)
  have fits' := f.fits_frame w small.2 wide
  obtain ⟨g, k, -⟩ := exists_copies (ℕ × ℕ) T.countable W.countable Set.countable_empty d.symm
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨α, ⟨u, v⟩, a, b⟩ := (((dist_core (F.subset m) fits k (half_pos e)).and (τ.tendsto_app_thin.eventually (dist_core (F'.subset (f.mem m))
    fits' (g := g) (by rwa [f.sites_eq m, f.sites_eq w]) (half_pos e)))).and ((S.thin_fits (F.subset m)).and (S.thin_fits fits.mem))).exists
  obtain ⟨n, u, v⟩ := (u.and v).exists
  have c := F.const_D m w d.symm a b
  have t := F.const_space m
  have i := F.const.inf t (r W w ψ)
  have z := F.const.toClass.sup c i
  refine (dist_triangle_right ..).trans ((add_le_add (le_of_eq_of_le ?_ (u x).le) (v x').le).trans_eq (add_halves ε))
  rw [← f.emb.dist_eq (r T m ψ) (core_mem z n), map_core f.emb z, f.emb.map_sup c i, f.emb.map_inf t (r W w ψ), (h W w ψ fits fits').2,
    f.map_D m w d.symm a b, f.map_space m, ← f.map_space w, f.emb.rk_eq (F.const_space w)]

variable (r : S.Rigid γ x) (r' : S'.Rigid (τ.aut γ) x') {T : Frame Ω G P} (m : T ∈ F.frames)
  (h : ∃ᶠ α in thin G, ∀ ε > 0, ∃ (g : G) (C : Ω.Sub Unit), F.const C ∧ dist (T.K (g • x) α) C ≤ ε ∧
    dist ((f.frame T).K (τ.aut g • x') (τ.app α)) (f.emb C) ≤ ε)
include r r' m h

theorem exists_concentrated {θ θ' : Profile G} (p : 0 < θ 1) (p' : 0 < θ' 1) {ε : ℝ} (e : 0 < ε) (one : ε ≤ 1) :
    ∀ᶠ B in late F, ∀ᶠ A in late F, ∃ Y, F.const Y ∧ On (A.sites ∪ B.sites) Y ∧ Y < A.space ⊓ B.space ∧
      exc (A.K x θ ⊓ B.space) Y ≤ ε * exc (A.space ⊓ B.space) Y ∧
      exc ((f.frame A).K x' θ' ⊓ (f.frame B).space) (f.emb Y) ≤ ε * exc (A.space ⊓ B.space) Y := by
  obtain ⟨α, h, z, fits, u, v⟩ := (h.and_eventually (thin_ne_zero.and ((S.thin_fits (F.subset m)).and ((eventually_fixed_locus_excess_le F r p (F.subset m)).and
    (τ.tendsto_app_thin.eventually (eventually_fixed_locus_excess_le F' r' p' (F'.subset (f.mem m)))))))).exists
  have pos := mul_pos T.unit_pos (area_pos.2 z)
  have same : (f.frame T).unit * (τ.app α).area = T.unit * α.area := by
    have := f.emb.rk_eq (F.const_space m)
    rw [f.map_space m, Frame.rk_space, Frame.rk_space, f.width_eq m, mul_pow, ← mul_assoc] at this
    rw [τ.area_app, ← mul_assoc, mul_right_cancel₀ (pow_pos T.width_pos 2).ne' this]
  obtain ⟨g, C, c, near, near'⟩ := h (ε / 8 * (T.unit * α.area)) (by positivity)
  obtain ⟨δ, q, area⟩ := α.exists_lower_area (ε := ε / 8 * α.area) (mul_pos (by positivity) (area_pos.2 z))
  filter_upwards [u g C, f.tendsto_frame₂.eventually (v (τ.aut g) (f.emb C)), eventually_mem_frames₂ F, eventually_disjoint_sites₂ F T.countable, eventually_on_compl_sites₂ F C] with B u v b db ob
  obtain ⟨β, p, u, v, fb⟩ := exists_thin (u.and ((τ.tendsto_app_thin.eventually v).and (S.thin_fits (F.subset b))))
  filter_upwards [u, f.tendsto_frame₂.eventually v, eventually_mem_frames₂ F, eventually_disjoint_sites₂ F T.countable, eventually_disjoint_sites₂ F B.countable, eventually_on_compl_sites₂ F C, eventually_fits_of_tsupport_subset F fb.small,
    eventually_fits_of_tsupport_subset F fits.small] with A u v a da d oa fa w
  obtain ⟨Y, y, lo, hi, n, k⟩ := lower_bound_functional r.fixed p fits (α.inside_lower q) g fa.mem fb.mem d (da.union_left db)
    (Set.compl_union .. ▸ On.inter oa ob)
  have c₁ := F.const_space a; have c₂ := F.const_space b; have c₃ := F.const_space m
  have c₄ := F.const_D a b d fa fb
  have c₅ := F.const_D a (F.translate_mem b γ) d fa (fb.translate γ)
  have c₆ := F.const_D (F.translate_mem a g⁻¹) m da (w.translate _) fits
  have k : (1 - ε / 2) * (T.unit * α.area) * exc (A.space ⊓ B.space) Y < score T α g C A B Y := by
    refine k.trans_lt' (mul_comm (exc _ Y) _ ▸ mul_lt_mul_of_pos_left ?_ n)
    linarith [mul_pos e pos, mul_le_mul_of_nonneg_left area T.unit_pos.le]
  obtain ⟨Y, cy, y, lo, hi, k⟩ := exists_rational (k := F.const) (by in_class) c₃ (by in_class) (Class.sup _ c₄ c₅)
    (Class.inf _ (On.inl A.on_space) (On.inr B.on_space)) (Class.sup _ (A.on_D B β) (A.on_D (B.translate γ) β)) y
    (On.compl T.on_space (da.union_left db)) lo hi (mul_nonneg (by linarith) pos.le)
    (by linarith [S.exc_K fits x, excess_le_rk₂ T.space (T.K x α), mul_pos e pos]) k
  have u := u Y y lo hi.le
  have v := v (f.emb Y) (by rw [f.sites_eq a, f.sites_eq b]; exact f.emb.on cy y)
  have n := exc_nonneg (A.space ⊓ B.space) Y
  rw [same, score, quotientTensorCorank, locus, ← map_inv, ← f.frame_translate a, ← f.frame_translate b, ← f.map_D a b d fa fb,
    ← f.map_D a (F.translate_mem b γ) d fa (fb.translate γ), ← f.map_D (F.translate_mem a g⁻¹) m da (w.translate _) fits] at v
  generalize hz : exc ((f.frame A).K x' θ' ⊓ (f.frame B).space) (f.emb Y) = t at v
  simp (disch := in_class) only [← f.map_space a, ← f.map_space b, ← f.map_space m, ← f.emb.map_inf, ← f.emb.map_sup, f.emb.exc_apply_apply, f.emb.le_iff] at v
  have v := v lo hi.le
  unfold score quotientTensorCorank at u; unfold quotientTensorCorank at k
  grw [near] at u; grw [near'] at v
  refine ⟨Y, cy, y, hi, ?_, ?_⟩ <;> refine le_of_mul_le_mul_right ?_ pos
  · linarith [mul_nonneg n (mul_pos e pos).le]
  · rw [hz]; linarith [mul_nonneg n (mul_pos e pos).le]

theorem rigid : F.Rational x ∧ ∀ T ∈ F.frames, ∀ ψ, f.emb (T.K x ψ) = (f.frame T).K x' (τ.app ψ) := f.law_of_fits fun L l ψ fits fits' => by
  have near (ε : ℝ) (e : 0 < ε) : ∃ X, F.const X ∧ dist X (L.K x ψ) < ε ∧ dist (f.emb X) ((f.frame L).K x' (τ.app ψ)) < ε := by
    obtain ⟨δ, e, one, small⟩ : ∃ δ > 0, δ ≤ 1 ∧ 4 * δ < ε := ⟨min 1 (ε / 5), by positivity, by simp, by linarith [min_le_right 1 (ε / 5)]⟩
    obtain ⟨θ, p, u⟩ := exists_thin (dist_down F fits e x)
    obtain ⟨θ', p', v⟩ := exists_thin (dist_down F' fits' e x')
    obtain ⟨B, k, u, v, b⟩ := ((f.exists_concentrated r r' m h p p' e one).and (u.and ((f.tendsto_frame₂.eventually v).and (eventually_mem_frames₂ F)))).exists
    obtain ⟨A, ⟨Y, y, o, lt, k, k'⟩, u, v, a, d, w⟩ := (k.and (u.and ((f.tendsto_frame₂.eventually v).and ((eventually_mem_frames₂ F).and
      ((eventually_disjoint_sites₂ F L.countable).and (eventually_fits_of_tsupport_subset F fits.small)))))).exists
    have n := F.const.inf (F.const_space a) (F.const_space b)
    have t := F.const_D a l d w fits
    have z := F.const.inf t (F.const_space b)
    obtain ⟨c, i, off⟩ := F.rich.exists_cancel (le_baseConstantPart y) n lt (A.countable.union B.countable) o
      (Class.inf _ (On.inl A.on_space) (On.inr B.on_space)) L.countable
    refine ⟨_, i.down y z, (u c rfl rfl off k).trans_lt small, lt_of_le_of_lt ?_ small⟩
    rw [c.pmap_down f.emb i y n z, f.emb.map_inf t (F.const_space b), f.map_D a l d w fits, f.map_space b]
    exact v _ (by rw [f.sites_eq a, f.sites_eq b]) (by rw [f.emb.map_inf (F.const_space a) (F.const_space b), f.map_space a, f.map_space b])
      (by simpa [f.sites_eq l, Cancel.pmap] using off) (by rwa [f.emb.exc_apply_apply n y])
  have c : F.const (L.K x ψ) := (F.const.closed _).closure_subset <| Metric.mem_closure_iff.2 fun ε e =>
    (near ε e).imp fun X k => ⟨k.1, dist_comm X _ ▸ k.2.1⟩
  refine ⟨c, eq_of_forall_dist_le fun ε e => ?_⟩
  obtain ⟨X, k, a, b⟩ := near _ (half_pos e)
  rw [← f.emb.dist_eq k c] at a
  exact (dist_triangle_left ..).trans ((add_le_add a.le b.le).trans_eq (add_halves ε))

end SteinbergRankThree.Surface.Ground.Hom
