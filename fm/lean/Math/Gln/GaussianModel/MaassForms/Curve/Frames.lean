import Gln.GaussianModel.MaassForms.Curve.Frames.FreeAction

noncomputable section

namespace Maass

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {k k' : Lin} [Tensor k] [Tensor k'] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ] {I : Type*}

namespace Frame

variable [LocallyFree G P] (T T' : Frame k G P) {E E' A B : Divisor G P} {ψ φ : Profile G}

@[gcongr] theorem K_anti (h : E ≤ E') : T.K E' ≤ T.K E := Frames.K_anti T h
theorem K_le (E) : T.K E ≤ T.K 0 := Frames.K_le T E
theorem K_add (h : Disjoint E E') : T.K (E + E') = T.K E ⊓ T.K E' := Frames.K_add T h
theorem K_sum {s : Finset I} {E : I → Divisor G P} (h : (s : Set I).PairwiseDisjoint E) :
    T.K (∑ i ∈ s, E i) = T.K 0 ⊓ s.inf fun i => T.K (E i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n r =>
    rw [Finset.coe_cons, Set.pairwiseDisjoint_insert_of_notMem n] at h
    rw [Finset.sum_cons, T.K_add (Finset.sum_induction _ _ (by simp +contextual) disjoint_bot_right h.2), r h.1, Finset.inf_cons, inf_left_comm]

theorem K_inf (h : (E ⊔ E').mass ≤ T.width) : T.K (E ⊓ E') = T.K E ⊔ T.K E' := Frames.K_inf T h
theorem K_eq_bot : T.K E = ⊥ ↔ T.width ≤ E.mass := Frames.K_eq_bot T
theorem rk_K_of_le (h : E.mass ≤ T.width) : rk (T.K E) = T.unit * (T.width - E.mass) := Frames.rk_K_of_le T h
theorem excess_kernel_le (E E') : exc (T.K E) (T.K E') ≤ T.unit * (E' - E).mass := Frames.excess_kernel_le_mass T E E'
theorem tendsto_K_lower (E : Divisor G P) : Tendsto (fun δ => T.K (E.lower δ)) (𝓝 0) (𝓝 (T.K E)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun δ => ?_)
    (by simpa using (E.tendsto_mass_lower.const_sub E.mass).const_mul T.unit))
  have l : E.lower δ ≤ E := fun x => by simp
  rw [dist_eq_excess_add_excess, excess_eq_zero₂.2 (T.K_anti l), add_zero, ← Divisor.mass_sub l]; exact T.excess_kernel_le ..

theorem dist_K_about_le (ψ φ : Profile G) (x : P) : dist (T.K (ψ.about x)) (T.K (φ.about x)) ≤ T.unit * ((ψ - φ).mass + (φ - ψ).mass) := by
  rw [dist_eq_excess_add_excess]; linarith [Frames.excess_kernel_about_le T ψ φ x, Frames.excess_kernel_about_le T φ ψ x]

theorem continuous_K (ψ : Profile G) (x : P) : Continuous fun g : G => T.K (ψ.about (g • x)) := by
  refine continuous_iff_continuousAt.2 fun g => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun u => ?_)
    (by simpa using ((ψ.tendsto_mass_about.comp ((continuous_mul_const g⁻¹).tendsto' g 1 (by simp))).const_mul T.unit).const_mul 2))
  simpa [dist_eq_two_mul_excess, T.rk_K, Divisor.about_about, mul_smul] using Frames.excess_kernel_about_le T (ψ.about (u * g⁻¹)) ψ (g • x)

@[simp] theorem sub_zero : T.sub 0 = T := by apply Frame.ext <;> simp [funext_iff]
@[simp] theorem sub_sub (E E') : (T.sub E).sub E' = T.sub (E + E') := by apply Frame.ext <;> simp [funext_iff, add_assoc, _root_.sub_sub]

def mark (E : Divisor G P) (X : k.Sub ι) : k.Sub ι := (T.K E).pow ι ⊔ X ⊓ (T.K 0).pow ι

def jets (E : Divisor G P) (S X : k.Sub ι) : ℝ := exc S (T.mark E X) / T.unit

variable {S S' X Y : k.Sub ι}

theorem rk_mark (o : On T.sitesᶜ X) (h : E.mass ≤ T.width) : rk (T.mark E X) = T.unit * (Nat.card ι * (T.width - E.mass) + E.mass * rk X) := by
  have i (E) := (On.indep_compl (T.on_K E) o).symm
  rw [mark, rk_layer_pow (i 0) (i E) (T.K_le E), T.rk_K_of_le h, T.rk_K_of_le (by simpa using E.mass_nonneg.trans h), Divisor.mass_zero]; ring

theorem mark_inf (o : On T.sitesᶜ X) (o' : On T.sitesᶜ Y) (E) : T.mark E (X ⊓ Y) = T.mark E X ⊓ T.mark E Y := by
  have := T.on_K 0; have := T.on_K E
  refine layer_pow_inf ?_ ?_ ?_ ?_ (T.K_le E) <;> indep

theorem mark_sup (o : On T.sitesᶜ X) (o' : On T.sitesᶜ Y) (E) : T.mark E (X ⊔ Y) = T.mark E X ⊔ T.mark E Y := by
  have := T.on_K 0
  apply layer_pow_sup <;> indep

theorem mark_comap (o : On T.sitesᶜ X) (f : Mat κ ι) (E) : T.mark E (X.comap f) = (T.mark E X).comap f ⊓ (T.K 0).pow κ :=
  (layer_pow_comap (On.indep_compl (T.on_K E) o).symm (T.K_le E) f).symm

theorem map_mark_le (f : Mat ι κ) (E) : (T.mark E X).map f ≤ T.mark E (X.map f) := by
  have l (Q : k.Sub Unit) : Q.pow ι ≤ (Q.pow κ).comap f := by simpa using comap_inf_pow ⊤ Q f
  rw [mark, Lin.Sub.map_sup]
  exact sup_le_sup (map_le_iff.2 (l _)) (le_inf (Lin.Sub.map_mono f inf_le_left) (map_le_iff.2 (inf_le_right.trans (l _))))

theorem jets_triangle (o : On T.sitesᶜ X) (o' : On T.sitesᶜ Y) (E S) : T.jets E S Y ≤ T.jets E S X + E.mass * exc X Y := by
  have i (E) := (On.indep_compl (T.on_K E) o).symm
  have j (E) := (On.indep_compl (T.on_K E) o').symm
  have a := excess_triangle₄ S (T.mark E X) (T.mark E Y)
  have b : exc (T.mark E X) (T.mark E Y) = _ := exc_pow_sup_inf_pow (i 0) (i E) (j 0) (j E) (T.K_le E)
  have c := T.excess_kernel_le 0 E
  rw [excess_of_ge₂ (T.K_le E), tsub_zero] at c
  rw [jets, jets, div_le_iff₀ T.unit_pos, add_mul, div_mul_cancel₀ _ T.unit_pos.ne']
  linarith [mul_le_mul_of_nonneg_left c (exc_nonneg X Y)]

theorem interpolate {s : Finset I} {E : I → Divisor G P} {X : I → k.Sub ι} (d : (s : Set I).PairwiseDisjoint E)
    (m : ∑ i ∈ s, (E i).mass = T.width) (o : ∀ i ∈ s, On T.sitesᶜ (X i)) (l : S ≤ (T.K 0).pow ι) (f : Mat ι κ) :
    rk (S.map f) / T.unit ≤ ∑ i ∈ s, ((E i).mass * rk ((X i).map f) + T.jets (E i) S (X i)) ∧
      rk (S ⊓ ker f) / T.unit ≤ ∑ i ∈ s, ((E i).mass * rk (X i ⊓ ker f) + T.jets (E i) S (X i)) := by
  have r {κ : Type} [Finite κ] {S' : k.Sub κ} {Y : I → k.Sub κ} (o : ∀ i ∈ s, On T.sitesᶜ (Y i)) (l : S' ≤ (T.K 0).pow κ)
      (e : ∀ i ∈ s, exc S' (T.mark (E i) (Y i)) ≤ exc S (T.mark (E i) (X i))) :
      rk S' / T.unit ≤ ∑ i ∈ s, ((E i).mass * rk (Y i) + T.jets (E i) S (X i)) := by
    have z : S' ⊓ s.inf (fun i => (T.K (E i)).pow κ) = ⊥ := le_bot_iff.1 fun x h => funext fun j => congrFun (mem_bot.1
      (((T.K_sum d).symm.trans (T.K_eq_bot.2 (by simp [m]))).le ⟨mem_pow.1 (l h.1) j, mem_finsetInf.2 fun i n => mem_pow.1 (mem_finsetInf.1 h.2 i n) j⟩)) ()
    have a := (excess_mono₃ Finset.le_inf_const le_rfl).trans (exc_finsetInf_le_sum₂ s (fun _ => S') fun i => (T.K (E i)).pow κ)
    rw [excess_eq_rank_sub_rank_inf₂, z, rk_bot, _root_.sub_zero] at a
    refine (div_le_div_of_nonneg_right a T.unit_pos.le).trans (Finset.sum_div .. |>.trans_le (Finset.sum_le_sum fun i n => ?_))
    have := (T.jets_triangle (o i n) (Class.bot _) (E i) S').trans (add_le_add (div_le_div_of_nonneg_right (e i n) T.unit_pos.le) le_rfl)
    simpa [jets, mark, add_comm] using this
  refine ⟨r (fun i n => Class.map _ (o i n)) (map_le_iff.2 (l.trans (by simpa using comap_inf_pow ⊤ (T.K 0) f)))
    fun i _ => (excess_mono₃ le_rfl (T.map_mark_le ..)).trans (excess_map_le₃ ..), r (fun i n => by have := o i n; in_class) (inf_le_left.trans l) fun i n => ?_⟩
  rw [T.mark_inf (o i n) (by in_class)]
  refine (excess_inf_le₂ ..).trans ?_
  rw [excess_eq_zero₂.2 (show S ⊓ ker f ≤ T.mark (E i) (ker f) by unfold mark; order), add_zero]; exact excess_mono₃ inf_le_left le_rfl

variable [Complete k]

theorem le_D {X} : X ≤ T.D T' ψ ↔ ∀ A B, IsBox ψ A B → X ≤ T.box T' A B := Frames.le_D T T'
theorem D_le_box (h : IsBox ψ A B) : T.D T' ψ ≤ T.box T' A B := Frames.D_le_box T T' h
theorem D_le (ψ) : T.D T' ψ ≤ T.K 0 ⊓ T'.K 0 := Frames.D_le T T' ψ
theorem box_eq (d : Disjoint T.sites T'.sites) (A B) : T.box T' A B = (T.K A ⊔ T'.K B) ⊓ (T.K 0 ⊓ T'.K 0) := by simp [Frames.sup_inf_K d, box]
theorem D_symm (ψ : Profile G) : T'.D T ψ.star = T.D T' ψ := Frames.D_symm T T' ψ
@[gcongr] theorem D_anti (h : ψ ≤ φ) : T.D T' φ ≤ T.D T' ψ :=
  (T.le_D T').2 fun _ _ b => T.D_le_box T' fun y x p q => (b y x p q).trans (Divisor.about_mono h x y)

@[simp] theorem D_zero : T.D T' 0 = T.K 0 ⊓ T'.K 0 := by
  refine (T.D_le T' 0).antisymm ((T.le_D T').2 fun A B b => ?_)
  by_cases z : A ≤ 0
  · exact le_sup_of_le_left (inf_le_inf_right _ (T.K_anti z))
  obtain ⟨y, p⟩ : ∃ y, 0 < A y := by simpa only [Divisor.le_def, Divisor.zero_apply, not_forall, not_le] using z
  exact le_sup_of_le_right (inf_le_inf_left _ (T'.K_anti fun x => not_lt.1 fun q => (add_pos p q).not_ge (by simpa using b y x p q)))

theorem on_D (ψ) : On (T.sites ∪ T'.sites) (T.D T' ψ) :=
  On.of_tendsto (Frames.tendsto_D T T' ψ) (.of_forall fun _ => by
    have a (E) := On.inl (T := T'.sites) (T.on_K E); have b (E) := On.inr (S := T.sites) (T'.on_K E); unfold box; in_class)

theorem D_move (g ψ) : (T.move g).D (T'.move g) ψ = perm g (T.D T' ψ) := Frames.D_emb T T' (perm g) (fun _ => rfl) (fun _ => rfl) ψ
theorem D_map [Complete k'] (j : SitedFieldEmbedding k k') (ψ) : (T.map j).D (T'.map j) ψ = j (T.D T' ψ) := Frames.D_emb T T' j.toEmb (fun _ => rfl) (fun _ => rfl) ψ
theorem D_translate (g g' : G) (ψ : Profile G) : (T.translate g).D (T'.translate g') ψ = T.D T' (g • ψ.about g'⁻¹) := Frames.D_translate ..
theorem D_sub_le (E E' ψ) : (T.sub E).D (T'.sub E') ψ ≤ T.D T' ψ ⊓ (T.K E ⊓ T'.K E') :=
  le_inf ((T.le_D T').2 fun _ _ b => (D_le_box _ _ b).trans (by simp only [box, sub_K]; gcongr <;> exact le_add_self))
    (by simpa only [sub_K, add_zero] using (T.sub E).D_le (T'.sub E') ψ)

theorem exists_boxes (ψ) {ε : ℝ} (h : 0 < ε) : ∃ s : Finset (Divisor G P × Divisor G P), (∀ p ∈ s, IsBox ψ p.1 p.2) ∧
    exc (T.K 0 ⊓ T'.K 0 ⊓ s.inf fun p => T.box T' p.1 p.2) (T.D T' ψ) ≤ ε := by
  obtain ⟨s, l⟩ := (Metric.tendsto_nhds.1 (Frames.tendsto_D T T' ψ) ε h).exists
  refine ⟨s.map (.subtype _), Finset.forall_mem_map.2 fun p _ => p.2, ?_⟩
  rw [Finset.inf_map]; exact (excess_mono₃ inf_le_right le_rfl).trans ((excess_le_dist₂ ..).trans l.le)

def mul (α : Profile G) (B : Divisor G P) (X : k.Sub ι) : k.Sub ι := (X ⊔ (T.D T' α).pow ι) ⊓ (T.K 0 ⊓ T'.K B).pow ι

end Frame

structure Divisor.Uniform [LocallyFree G P] (s : Set (Divisor G P)) : Prop where
  continuous : ∀ δ > 0, ∀ᶠ u : G in 𝓝 1, ∀ E ∈ s, ∀ x, |E (u • x) - E x| ≤ δ
  bounded : ∃ M, ∀ E ∈ s, ∃ B : Divisor G P, B.mass ≤ M ∧ ∀ x, 0 < E x → E x ≤ M ∧ 1 ≤ B x

namespace Divisor.Uniform

variable [LocallyFree G P] {s t : Set (Divisor G P)}

theorem about (ψ : Profile G) : Uniform (.range (ψ.about : P → _)) := by
  have b (φ : Profile G) : ∃ M, ∀ x y : P, φ.about x y ≤ M := by
    obtain ⟨n, α, g, h, rfl⟩ := φ.exists_cells ((thin_about (P := P)).and (thin_le one_pos))
    refine ⟨∑ _ : Fin n, 1, fun x y => ?_⟩
    simp only [about_sum, about_about, Divisor.sum_apply]
    refine Finset.sum_le_sum fun i _ => not_lt.1 fun l => l.not_ge ?_
    obtain ⟨u, p, rfl⟩ := about_pos.1 (one_pos.trans l)
    exact ((h i).1.1 u _ p).trans_le ((h i).1.2 u)
  obtain ⟨K, c, n⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨χ, e⟩ : ∃ χ : Profile G, ∀ u ∈ K, ∀ v, 0 < ψ (u * v) → χ v = 1 := by
    obtain ⟨f, a, -, s, r⟩ := exists_continuous_one_zero_of_isCompact (c.inv.mul ψ.hasCompactSupport) isClosed_empty (by simp)
    exact ⟨ofFun f (fun u => (r u).1) f.continuous s, fun u m v p => a ⟨u⁻¹, by simpa, _, subset_tsupport ψ p.ne', by simp⟩⟩
  have e₁ (v) : 0 < ψ v → χ v = 1 := by simpa using e 1 (mem_of_mem_nhds n) v
  refine ⟨fun δ p => ?_, ?_⟩
  · obtain ⟨M, b⟩ := b χ
    obtain ⟨ε, p, l⟩ := exists_pos_mul_lt p M
    filter_upwards [n, χ.hasCompactSupport.eventually_forall_of_forall_eventually (x₀ := (1 : G)) (P := fun u v => |ψ (u * v) - ψ v| < ε)
      fun v _ => ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)] with u m h
    rintro _ ⟨x, rfl⟩ y
    have r (v) : (u⁻¹ • ψ) v ≤ (ψ + ε • χ) v ∧ ψ v ≤ (u⁻¹ • ψ + ε • χ) v := by
      have := e u m v; have := e₁ v; have := ψ.nonneg v; have := ψ.nonneg (u * v); have := mul_nonneg p.le (χ.nonneg v)
      simp only [translate_apply, inv_inv, smul_eq_mul, Divisor.add_apply, Divisor.smul_apply, max_eq_left p.le]
      by_cases z : χ v = 1
      · have := abs_lt.1 (h v (subset_tsupport χ (by simp [z]))); rw [z]; constructor <;> linarith
      · constructor <;> linarith [not_lt.1 (mt (e u m v) z), not_lt.1 (mt (e₁ v) z)]
    have a := Divisor.le_def.1 (about_mono (fun v => (r v).1) x) y
    have a' := Divisor.le_def.1 (about_mono (fun v => (r v).2) x) y
    simp only [about_add, about_smul, ← translate_about, translate_apply, inv_inv, Divisor.add_apply, Divisor.smul_apply, max_eq_left p.le] at a a'
    exact abs_le.2 ⟨by linear_combination a' + ε * b x y + l, by linear_combination a + ε * b x y + l⟩
  obtain ⟨M, b⟩ := b ψ
  refine ⟨max M χ.mass, Set.forall_mem_range.2 fun x => ⟨χ.about x, by simp, fun y p => ⟨le_max_of_le_left (b x y), ?_⟩⟩⟩
  obtain ⟨u, q, rfl⟩ := about_pos.1 p
  exact e₁ u q ▸ le_about χ u x

theorem mono (h : Uniform t) (l : s ⊆ t) : Uniform s :=
  ⟨fun δ p => (h.1 δ p).mono fun _ h E m => h E (l m), h.2.imp fun _ h E m => h E (l m)⟩

theorem union (h : Uniform s) (h' : Uniform t) : Uniform (s ∪ t) := by
  obtain ⟨⟨M, b⟩, M', b'⟩ := And.intro h.2 h'.2
  exact ⟨fun δ p => ((h.1 δ p).and (h'.1 δ p)).mono fun _ h E m => m.elim (h.1 E) (h.2 E), max M M', fun E m =>
    m.elim (fun m => (b E m).imp (by simp +contextual)) fun m => (b' E m).imp (by simp +contextual)⟩

private theorem image2 (h : Uniform s) (h' : Uniform t) {f : Divisor G P → Divisor G P → Divisor G P}
    (c : ∀ E F x y, |f E F x - f E F y| ≤ |E x - E y| + |F x - F y|) (l : ∀ E F, f E F ≤ E + F) : Uniform (.image2 f s t) := by
  obtain ⟨⟨M, b⟩, M', b'⟩ := And.intro h.2 h'.2
  refine ⟨fun δ p => ((h.1 _ (half_pos p)).and (h'.1 _ (half_pos p))).mono fun u h => Set.forall_mem_image2.2 fun E m F n x => ?_,
    M + M', Set.forall_mem_image2.2 fun E m F n => ?_⟩
  · linarith [c E F (u • x) x, h.1 E m x, h.2 F n x]
  obtain ⟨⟨B, w, b⟩, B', w', b'⟩ := And.intro (b E m) (b' F n)
  refine ⟨B + B', by rw [mass_add]; linarith, fun x p => ?_⟩
  have l : f E F x ≤ E x + F x := l E F x
  rcases (le_or_gt (E x) 0).imp_right (b x) with a | a <;> rcases (le_or_gt (F x) 0).imp_right (b' x) with a' | a' <;> constructor <;>
    linarith [B.mass_nonneg, B'.mass_nonneg, B.nonneg x, B'.nonneg x, show (B + B') x = B x + B' x from rfl]

theorem add (h : Uniform s) (h' : Uniform t) : Uniform (.image2 (· + ·) s t) :=
  image2 h h' (fun _ _ _ _ => by simp only [Divisor.add_apply]; grind) fun _ _ => le_rfl

theorem sub (h : Uniform s) (h' : Uniform t) : Uniform (.image2 (· - ·) s t) :=
  image2 h h' (fun _ _ _ _ => by simp only [Divisor.sub_apply]; grind) fun _ _ => tsub_le_self.trans le_self_add

theorem smul (h : Uniform s) (M : ℝ) : Uniform (.image2 (· • ·) (.Iic M) s) := by
  obtain ⟨N, b⟩ := h.2
  refine ⟨fun δ p => ?_, max N (max M 0 * N), Set.forall_mem_image2.2 fun c (l : c ≤ M) E m => (b E m).imp fun B b => ⟨by simp [b.1], fun x p => ?_⟩⟩
  · obtain ⟨ε, p, e⟩ := exists_pos_mul_lt p (max M 0)
    refine (h.1 ε p).mono fun u h => Set.forall_mem_image2.2 fun c (l : c ≤ M) E m x => le_trans ?_ e.le
    rw [Divisor.smul_apply, Divisor.smul_apply, ← mul_sub, abs_mul, abs_of_nonneg (le_max_right ..)]; gcongr; exact h E m x
  exact (b.2 x (pos_of_mul_pos_right p (le_max_right ..))).imp_left fun h => le_max_of_le_right (by rw [Divisor.smul_apply]; gcongr; simp)

theorem of_finite (h : s.Finite) : Uniform s := by
  refine h.induction_on _ ⟨by simp, by simp⟩ fun {E t} _ _ h => .union (s := {E}) ?_ h
  obtain ⟨n, α, x, -, rfl⟩ := E.exists_cells univ_mem
  exact Finset.sum_induction _ (fun E => Uniform {E}) (fun _ _ a b => by simpa using a.add b)
    ⟨fun δ p => by simp [p.le], 0, fun E e => ⟨0, by simp_all⟩⟩ fun i _ => (Uniform.about (α i)).mono (by simp)

end Divisor.Uniform

namespace Curve

variable [Points G P] (C : Curve k G P) {T T' : Frame k G P} {ψ : Profile G}

@[simps] def map (j : SitedFieldEmbedding k k') : Curve k' G P :=
  ⟨(·.map j) '' C.frames, C.bound, C.nhd, C.bound_nonneg, C.nhd_mem, fun w => Set.exists_mem_image.2 (C.unbounded w),
    by rintro _ ⟨T, m, rfl⟩ E; exact ⟨_, C.sub_mem m E, rfl⟩, by rintro _ ⟨T, m, rfl⟩ g; exact ⟨_, C.translate_mem m g, rfl⟩,
    by rintro _ ⟨T, m, rfl⟩ g; exact ⟨_, C.move_mem m g, by apply Frame.ext <;> simp [funext_iff]⟩,
    by rintro _ _ ⟨T, m, rfl⟩ ⟨T', m', rfl⟩ d; exact Frames.compatible_emb (C.compatible m m' d) j.toEmb (fun _ => rfl) fun _ => rfl⟩

theorem exists_frame (w : ℝ) {R : Set Site} (c : R.Countable) : ∃ T ∈ C.frames, T.width = w ∧ Disjoint T.sites R := by
  obtain ⟨T, m, l⟩ := C.unbounded w
  obtain ⟨x⟩ := Points.nonempty G (P := P)
  obtain ⟨ψ, e, -⟩ := Divisor.exists_disjoint (0 : Divisor G P) x (sub_nonneg.2 l)
  obtain ⟨g, d⟩ := Site.exists_disjoint T.countable c
  exact ⟨_, C.move_mem (C.sub_mem m (ψ.about x)) g, by simp [e], d.symm⟩

variable [Complete k]

theorem _root_.Maass.Frame.castelnuovo (d : Disjoint T.sites T'.sites) {Y : k.Sub Unit}
    (h : ∀ δ > 0, ∃ᶠ β in thin G, ∀ ε > 0, ∃ᶠ x in far G P, exc Y (T.box T' ((ψ.lower δ).about x) (β.about x)) ≤ ε)
    (h' : ∀ δ > 0, ∃ᶠ β in thin G, ∀ ε > 0, ∃ᶠ x in far G P, exc Y (T.box T' (β.about x) ((ψ.star.lower δ).about x)) ≤ ε) :
    rk Y ≤ T.unit * T'.unit * (max (T.width - ψ.mass) 0 * max (T'.width - ψ.mass) 0) := by
  simpa using Frames.Boxed.rk_le (φ := ψ.star) h (by simpa only [Frames.Boxed, Frames.box_comm T T'] using h') d

section

variable {C} (m : T ∈ C.frames) (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites)

include d in
theorem _root_.Maass.Frame.rk_D_inf_le (ψ) (E E' : Divisor G P) : rk (T.D T' ψ ⊓ (T.K E ⊓ T'.K E')) ≤
    T.unit * T'.unit * (max (T.width - E.mass - ψ.mass) 0 * max (T'.width - E'.mass - ψ.mass) 0) := Frames.rk_D_inf_le d ψ E E'

include d in
theorem _root_.Maass.Frame.D_inf_K {E : Divisor G P} (h : T'.width ≤ E.mass + ψ.mass) : T.D T' ψ ⊓ T'.K E = ⊥ := by
  have := Frame.rk_D_inf_le d ψ 0 E
  rw [max_eq_right (a := T'.width - _ - _) (by linarith), ← inf_assoc, inf_eq_left.2 ((T.D_le T' ψ).trans inf_le_left)] at this
  exact rk_eq_zero.1 (le_antisymm (by simpa using this) (rk_nonneg _))

include m m' d

theorem excess_diagonal_le₂ (ψ) {E E' : Divisor G P} (h : E.mass ≤ T.width) (h' : E'.mass ≤ T'.width) : exc (T.K E ⊓ T'.K E') (T.D T' ψ) ≤
    T.unit * T'.unit * (ψ.mass * (T.width - E.mass + (T'.width - E'.mass)) + C.bound * ∫ g, ψ g ^ 2) := Frames.excess_inf_diagonal_le d m m' ψ h h'

end

theorem excess_move_zeros_le {s : Set (Divisor G P)} (u : Divisor.Uniform s) (W : ℝ) {η : ℝ} (p : 0 < η) : ∀ᶠ α in thin G,
    ∀ T ∈ C.frames, ∀ T' ∈ C.frames, Disjoint T.sites T'.sites → T.width + T'.width ≤ W → ∀ A ∈ s, ∀ A' ∈ s, ∀ B ∈ s, ∀ B' ∈ s,
      B + B' ≤ A + A' → ∀ ε ∈ Set.Icc 0 α.mass, B.mass + ε ≤ T.width → B'.mass + ε ≤ T'.width →
        exc (T.K A ⊓ T'.K A') (T.K B ⊓ T'.K B' ⊔ T.D T' α) ≤ T.unit * T'.unit * (η * α.mass + W * (α.mass - ε)) :=
  Frames.excess_inf_sup_diagonal_le C (fun t _ p => (Frames.thin_lowers (u.smul t).1 (u.smul t).2 p).mono fun _ h E m => h _ ⟨t, le_refl t, E, m, rfl⟩) W p

include C in
theorem eventually_free {K : Set G} (c : IsCompact K) : ∀ᶠ x in far G P, ∀ g ∈ K, g • x = x → ∀ y : P, g • y = y :=
  Frames.eventually_free C (fun w _ => C.exists_frame w) c

end Curve

end Maass
