import Gln.GaussianModel.MaassForms.Descent.Limit.Normalisation

namespace Maass.Descent.Limit
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {k Ω : Lin} [Tensor k] [Tensor Ω] {I : Type} {s s' : Finset I} {u : I} {δ δ' : ℝ} {N N' N'' : Ω.Sub Unit} {X Y Z : I → Ω.Sub Unit}
  {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {T T' : Frame Ω G P} {π : I → Divisor G P}

def Near (s : Finset I) (δ : ℝ) (N : Ω.Sub Unit) (X : I → Ω.Sub Unit) (N' : Ω.Sub Unit) (Y : I → Ω.Sub Unit) : Prop :=
  NearIso ⊤ δ N (fun i : s => X i) N' fun i => Y i

theorem Near.mono (h : Near s δ N X N' Y) (a : s' ⊆ s) (l : δ ≤ δ') : Near s' δ' N X N' Y := near_comp h (fun i : s' => ⟨i, a i.2⟩) l

theorem Near.of_exact (h : NearIso ⊤ 0 N X N' Y) (s) : Near s 0 N X N' Y := near_comp h _ le_rfl

theorem Near.map (h : Near s δ N X N' Y) (j : SitedFieldEmbedding Ω k) : Near s δ (j N) (fun i => j (X i)) (j N') fun i => j (Y i) := NearIso.map h j

def Congruent (s : Finset I) (u : I) (δ : ℝ) (X Y : I → Ω.Sub Unit) (D : Ω.Sub Unit) : Prop :=
  0 < rk (X u) ∧ rk (Y u ⊓ D) < δ * rk (Y u) ∧ rk (X u ⊓ D) < δ * rk (Y u) ∧ dist (Y u ⊔ D) (X u ⊔ D) < δ * rk (Y u) ∧
    ∀ i : s, dist (X i ⊓ Y u ⊔ D) (Y i ⊓ X u ⊔ D) < δ * rk (Y u)

theorem isOpen_congruent {T : Type*} [TopologicalSpace T] {X Y : T → I → Ω.Sub Unit} {D : T → Ω.Sub Unit} (x : Continuous X) (y : Continuous Y)
    (d : Continuous D) : IsOpen {t | Congruent s u δ (X t) (Y t) (D t)} := by
  simp only [Congruent, Set.ofPred_and, Set.ofPred_forall]
  refine .inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (isOpen_iInter_of_finite fun i => ?_)))) <;> apply isOpen_lt <;> fun_prop

theorem exists_list {M : Type*} [PseudoMetricSpace M] {X : I → M} {V} (h : V ∈ 𝓝 X) :
    ∃ s : Finset I, ∃ δ > 0, ∀ Y : I → M, (∀ i ∈ s, dist (Y i) (X i) ≤ δ) → Y ∈ V := by
  rw [nhds_pi, mem_pi'] at h
  obtain ⟨s, t, n, h⟩ := h
  obtain ⟨δ, p, b⟩ := (s.eventually_all.2 fun i _ => eventually_closedBall_subset (n i)).exists_gt
  exact ⟨s, δ, p, fun Y d => h fun i m => b i m (d i m)⟩

theorem width_pos (t : T.K 0 = ⊤) : 0 < T.width := by
  by_contra! l
  simpa [t] using congr(rk $((T.K_eq_bot (E := 0)).2 (by simpa)) = 1)

variable [Complete Ω]

theorem Near.symm (h : Near s δ N X N' Y) (l : ∀ i, X i ≤ N) (l' : ∀ i, Y i ≤ N') : Near s δ N' Y N X := NearIso.symm h (fun _ => l _) fun _ => l' _

theorem Near.trans (h : Near s δ N X N' Y) (h' : Near s δ' N' Y N'' Z) (l : ∀ i, Y i ≤ N') : Near s (δ + δ') N X N'' Z := NearIso.trans h h' fun _ => l _

theorem exists_congruent (f : Surjective π) (m : T ∈ C.frames) (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites) (t : T.K 0 = ⊤) (t' : T'.K 0 = ⊤)
    (w : T'.width = T.width) (s : Finset I) (p : 0 < δ) : ∃ u α, Congruent s u δ (fun i => T.K (π i)) (fun i => T'.K (π i)) (T.D T' α) := by
  classical
  have pw := width_pos t; have pu := T.unit_pos; have pu' := T'.unit_pos
  obtain ⟨A, a⟩ : ∃ A : Divisor G P, A.mass = T.width :=
    let ⟨x⟩ := Points.nonempty G (P := P); let ⟨ψ, e⟩ := exists_profile_mass G pw.le; ⟨ψ.about x, by simpa⟩
  let l := insert 0 (s.image π)
  have small {c : ℝ} (h : 0 < c) : ∀ᶠ α in thin G, α.mass < c := tendsto_mass_thin.eventually (gt_mem_nhds h)
  obtain ⟨α, mul, pα, lα, fit⟩ := ((C.excess_move_zeros_le ((Divisor.Uniform.of_finite l.finite_toSet).union (.smul (.of_finite (Set.finite_singleton A)) 1))
    (T.width + T.width) (η := δ / (4 * T.unit)) (by positivity)).and <| thin_mass_pos.and <| (small pw).and <|
    l.eventually_all.2 fun E _ => eventually_imp_distrib_left.2 (small (c := T.width - E.mass))).exists
  obtain ⟨u, e⟩ := f ((1 - α.mass / T.width) • A)
  have mu : (π u).mass = T.width - α.mass := by
    rw [e, Divisor.mass_smul, a, max_eq_left (sub_nonneg.2 ((div_le_one pw).2 lα.le))]; field_simp
  have mem : π u ∈ (l ∪ .image2 (· • ·) (.Iic (1 : ℝ)) {A} : Set _) := .inr ⟨_, sub_le_self 1 (div_pos pα pw).le, A, rfl, e.symm⟩
  have r : rk (T.K (π u)) = T.unit * α.mass := by simp [T.rk_K, mu]
  have r' : rk (T'.K (π u)) = T'.unit * α.mass := by simp [T'.rk_K, mu, w]
  have pos : 0 < δ * rk (T'.K (π u)) := by rw [r']; positivity
  have key (E) (h : E ∈ l) : dist (T.K E ⊓ T'.K (π u) ⊔ T.D T' α) (T'.K E ⊓ T.K (π u) ⊔ T.D T' α) < δ * rk (T'.K (π u)) := by
    obtain o | o := le_or_gt T.width E.mass
    · simpa [T.K_eq_bot.2 o, T'.K_eq_bot.2 (w ▸ o)] using pos
    have := fit E h (by linarith)
    have h₁ := mul T m T' m' d (by rw [w]) E (.inl h) _ mem _ mem E (.inl h) (add_comm ..).le _ ⟨pα.le, le_rfl⟩ (by linarith) (by linarith)
    have h₂ := mul T m T' m' d (by rw [w]) _ mem E (.inl h) E (.inl h) _ mem (add_comm ..).le _ ⟨pα.le, le_rfl⟩ (by linarith) (by linarith)
    have x (X Y D : Ω.Sub Unit) : exc (X ⊔ D) (Y ⊔ D) = exc X (Y ⊔ D) := by simp only [exc]; congr 2; ac_rfl
    have : T.unit * T'.unit * (δ / (4 * T.unit) * α.mass + (T.width + T.width) * (α.mass - α.mass)) = δ * rk (T'.K (π u)) / 4 := by
      rw [r']; field_simp; ring
    rw [dist_eq_excess_add_excess, x, x, inf_comm (T'.K E)]; linarith
  refine ⟨u, α, by rw [r]; positivity, ?_, ?_, by simpa [t, t'] using key 0 (by simp [l]),
    fun i => key _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem π i.2))⟩
  · rwa [inf_comm, Frame.D_inf_K d (by linarith), rk_bot]
  · rwa [inf_comm, ← T.D_symm, Frame.D_inf_K d.symm (by simp [mu]), rk_bot]

theorem exists_formula (f : Surjective π) (m : T ∈ C.frames) (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites) (t : T.K 0 = ⊤) (t' : T'.K 0 = ⊤)
    (w : T'.width = T.width) (s : Finset I) (p : 0 < δ) : ∃ (u : I) (b : Finset (I × I)) (s' : Finset I), ∃ δ' > 0, u ∈ s' ∧ s ⊆ s' ∧
      ∀ X Y : I → Ω.Sub Unit, (∀ i : s', dist (X i) (T.K (π i)) ≤ δ' ∧ dist (Y i) (T'.K (π i)) ≤ δ') →
        Congruent s u δ X Y (b.inf fun p => X p.1 ⊔ Y p.2) := by
  classical
  obtain ⟨u, α, h⟩ := exists_congruent f m m' d t t' w s p
  obtain ⟨ε, e, h⟩ := Metric.isOpen_iff.1 (isOpen_congruent (s := s) (u := u) (δ := δ) (X := fun _ i => T.K (π i)) (Y := fun _ i => T'.K (π i))
    continuous_const continuous_const continuous_id) (T.D T' α) h
  obtain ⟨b, box, l⟩ := T.exists_boxes T' α (half_pos e)
  simp only [t, t', top_inf_eq] at l
  replace h := h (a := b.inf fun p => T.box T' p.1 p.2)
    (by rw [Metric.mem_ball, dist_eq_excess_add_excess, excess_eq_zero₂.2 (Finset.le_inf fun p m => T.D_le_box T' (box p m))]; linarith)
  obtain ⟨b, rfl⟩ : ∃ a : Finset (I × I), a.image (Prod.map π π) = b := ⟨b.image (surjInv (f.prodMap f)), by simp [Finset.image_image, comp_def, surjInv_eq]⟩
  obtain ⟨s', δ', p', h⟩ := exists_list ((isOpen_congruent (s := s) (u := u) (δ := δ) (X := fun (Z : I → Ω.Sub Unit × Ω.Sub Unit) i => (Z i).1)
    (Y := fun Z i => (Z i).2) (D := fun Z => b.inf fun p => (Z p.1).1 ⊔ (Z p.2).2) (by fun_prop) (by fun_prop)
    (Continuous.finset_inf_apply fun _ _ => by fun_prop)).mem_nhds (x := fun i => (T.K (π i), T'.K (π i)))
    (by simpa [Frame.box, t, t', comp_def] using h))
  exact ⟨u, b, insert u (s ∪ s'), δ', p', by simp, by grind, fun X Y n => h (fun i => (X i, Y i)) fun i m => max_le_iff.2 (n ⟨i, by simp [m]⟩)⟩

variable [IsRich Ω] [Complete k] [IsRich k]

theorem rigid_top (f : Surjective π) (m : T ∈ C.frames) (t : T.K 0 = ⊤) (j : SitedFieldEmbedding k Ω) (s : Finset I) (p : 0 < δ) : ∃ s', ∃ δ' > 0,
    ∀ X Y : I → k.Sub Unit, (Near s' δ' ⊤ (fun i => j (X i)) ⊤ fun i => T.K (π i)) → (Near s' δ' ⊤ (fun i => j (Y i)) ⊤ fun i => T.K (π i)) →
      Near s δ ⊤ X ⊤ Y := by
  obtain ⟨g₀, d₀⟩ := Site.exists_disjoint T.countable T.countable
  have q : 0 < δ / 400 := by positivity
  obtain ⟨u, b, s', δ', p', mu, ls, h⟩ := exists_formula f m (C.move_mem m g₀) d₀ t (by simp [t]) rfl s q
  refine ⟨s', δ', p', fun X Y x y => ?_⟩
  obtain ⟨Θ, θ, x⟩ := exists_turn x
  obtain ⟨Φ, φ, y⟩ := exists_turn y
  obtain ⟨S, c, lT, oΘ, oΦ, oX, oY⟩ : ∃ S : Set Site, S.Countable ∧ T.sites ⊆ S ∧ On S Θ ∧ On S Φ ∧ (∀ i : s', On S (X i)) ∧ ∀ i : s', On S (Y i) :=
    Site.exists_large (by simp [eventually_and, eventually_on, Site.eventually_subset T.countable])
  obtain ⟨g, d⟩ := Site.exists_disjoint c c
  obtain ⟨τ, e, e'⟩ := Site.exists_glue₂ T.countable (T.countable.image g) 1 (g₀ * g⁻¹) (d.mono lT (Set.image_mono lT)) (by simpa [Set.image_image] using d₀)
  have ψ : IsPacking (perm g Φ) := isPacking_iff.2 (by simpa using (isPacking_iff.1 φ).hom (perm g).toHom)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Emb k Ω, ∀ i : s', dist (ρ (X i)) (T.K (π i)) ≤ δ' ∧ dist (ρ (perm g (Y i))) (perm g₀ (T.K (π i))) ≤ δ' := by
    refine ⟨(perm τ).comp ((turnEmb θ).comp ((turnEmb ψ).comp j.toEmb)), fun i => ⟨?_, ?_⟩⟩ <;> simp only [Emb.comp_apply]
    · rw [← On.fixed (T.on_K (π i)) e, Emb.dist_eq, turnEmb_of_indep ψ (On.indep (j.on (oX i)) (On.image oΦ g) d), turnEmb_apply]; exact x i
    have : perm τ (perm g (T.K (π i))) = perm g₀ (T.K (π i)) := by rw [On.congr (On.image (T.on_K _) g) e']; simp [perm_mul]
    have o : On S (turn Φ (j (Y i))) := turn_unit Φ _ ▸ (On S).relImage oΦ (j.on (oY i))
    rw [← this, Emb.dist_eq, turnEmb_apply ψ, j.map_perm, ← map_turn, turnEmb_of_indep θ (On.indep (On.image o g) oΘ d.symm), Emb.dist_eq]; exact y i
  obtain ⟨n, a, a', z, h⟩ : Congruent s u (δ / 400) X (fun i => perm g (Y i)) (b.inf fun p => X p.1 ⊔ perm g (Y p.2)) := by
    simpa only [Congruent, ← Hom.map_sup, ← Hom.map_finsetInf, ← Hom.map_inf, Emb.rk_eq, Emb.dist_eq] using h (fun i => ρ (X i)) (fun i => ρ (perm g (Y i))) hρ
  have ind {a b} (m : a ∈ s') (m' : b ∈ s') : Indep (X a) (perm g (Y b)) := On.indep (oX ⟨a, m⟩) (On.image (oY ⟨b, m'⟩) g) d
  have h₁ : Near s (200 * (δ / 400)) ⊤ X ⊤ fun i => perm g (Y i) :=
    NearIso.of_congruent (Q := perm g (Y u)) (Q' := X u) (D := b.inf fun p => X p.1 ⊔ perm g (Y p.2)) rich_top (by simp)
      (fun e => by rw [top_inf_eq] at e; simp [e] at a) (by simpa using n.ne') (by simp) (by simp) (fun i => ⟨le_top, ind (ls i.2) mu⟩)
      (fun i => ⟨le_top, (ind mu (ls i.2)).symm⟩) (by simp) q (by simpa using a.le) (by simpa using a'.le) (by simpa using z.le) fun i => by simpa using (h i).le
  exact (h₁.trans (Near.symm (near_perm _ g (half_pos p)) (by simp) (by simp)) (by simp)).mono le_rfl (by linarith)

theorem exists_frame_top (T : Frame Ω G P) (w : 0 < T.width) : ∃ U, T.IsCopy U ∧ U.K 0 = ⊤ ∧ NearIso ⊤ 0 (T.K 0) T.K ⊤ U.K := by
  obtain ⟨c, -⟩ := exists_cancel (E' := ⊥) (by simpa [bot_lt_iff_ne_bot, T.K_eq_bot]) T.countable (by simp) (T.on_K 0) Set.countable_empty
  have t : c.down (T.K 0) = ⊤ := by simpa using c.down_source (κ := Unit)
  have h := near_down c T.countable T.on_K
  refine ⟨⟨fun E => c.down (T.K E), T.width, T.width⁻¹, _, by positivity, (T.countable.union c.countable).union T.countable,
    fun E => c.on_down (T.on_K E), fun E => ?_, fun E E' => by rw [T.K_sup, c.down_inf (by simp)]⟩, ⟨rfl, fun n E δ p => by simpa only [t] using near_comp h E p.le⟩, t, h⟩
  rw [c.rk_down_of_le (c.off_new (T.on_K E)) (by simp) (by simpa using T.K_le E)]
  simp [T.rk_K, w.le, mul_div_mul_left _ _ T.unit_pos.ne', inv_mul_eq_div]

theorem exists_near_top (n : N ≠ ⊥) (X : I → Ω.Sub Unit) (s) : ∃ Y, Near s 0 N X ⊤ Y := by
  obtain ⟨S, c, o, -, x, -⟩ := exists_sites N N (fun i : s => X i) fun i => X i
  obtain ⟨d, -⟩ := exists_cancel n.bot_lt c (by simp) o Set.countable_empty
  exact ⟨fun i => d.down (X i), near_down d c x⟩

omit [IsRich Ω] in
theorem Near.rescale {N : k.Sub Unit} {X : I → k.Sub Unit} {j : SitedFieldEmbedding k Ω} (h : Near s δ (j N) (fun i => j (X i)) (T.K 0) fun i => T.K (π i))
    (w : 0 < T.width) (l : ∀ i, X i ≤ N) (e : NearIso ⊤ 0 (T.K 0) T.K ⊤ T'.K) :
    ∃ Y, Near s 0 N X ⊤ Y ∧ Near s δ ⊤ (fun i => j (Y i)) ⊤ fun i => T'.K (π i) := by
  obtain ⟨Y, y⟩ := exists_near_top (N := N) (fun z => (near_rk h (by simpa [T.K_eq_bot]) (by simp [l])).1 (by simp [z])) X s
  exact ⟨Y, y, by simpa using (((y.symm l (by simp)).map j).trans h (by simp [l])).trans (.of_exact (near_comp e π le_rfl) s) fun _ => T.K_le _⟩

theorem rigid (f : Surjective π) (m : T ∈ C.frames) (w : 0 < T.width) (j : SitedFieldEmbedding k Ω) (s : Finset I) (p : 0 < δ) : ∃ s', ∃ δ' > 0,
    ∀ (N N' : k.Sub Unit) (X X' : I → k.Sub Unit), (∀ i, X i ≤ N) → (∀ i, X' i ≤ N') → (Near s' δ' (j N) (fun i => j (X i)) (T.K 0) fun i => T.K (π i)) →
      (Near s' δ' (j N') (fun i => j (X' i)) (T.K 0) fun i => T.K (π i)) → Near s δ N X N' X' := by
  classical
  obtain ⟨U, c, t, e⟩ := exists_frame_top T w
  obtain ⟨s', δ', p', h⟩ := rigid_top (C := C.full) f ⟨T, m, c⟩ t j s p
  refine ⟨s ∪ s', δ', p', fun N N' X X' l l' x x' => ?_⟩
  obtain ⟨Y, y, n⟩ := x.rescale w l e
  obtain ⟨Y', y', n'⟩ := x'.rescale w l' e
  simpa using ((y.mono (by simp) le_rfl).trans (h Y Y' (n.mono (by simp) le_rfl) (n'.mono (by simp) le_rfl)) (by simp)).trans
    ((y'.symm l' (by simp)).mono (by simp) le_rfl) (by simp)

end Maass.Descent.Limit
