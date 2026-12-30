import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.Defs

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {E k F Ω Ω' : Lin} [Tensor E] [Tensor k] [Tensor F] [Tensor Ω] [Tensor Ω'] {ι α Λ Γ : Type} [Finite ι] [Finite α] {j : SitedFieldEmbedding E k} {c : SitedFieldEmbedding E F}
  {a : SitedFieldEmbedding k Ω} {b : SitedFieldEmbedding F Ω} {a' : SitedFieldEmbedding k Ω'} {b' : Galois.Point F Ω'} {S : Set Site}

theorem excess_point_le_excess (y : Galois.Point F Ω) (A B : F.Sub ι) : exc (y A) (y B) ≤ exc A B := by
  simpa [exc] using rk_mono (sup_le (y.mono (le_sup_left (a := A) (b := B))) (y.mono le_sup_right))

theorem point_sup (y : Galois.Point F Ω) {A B : F.Sub Unit} (a : On S A) (b : On Sᶜ B) : y (A ⊔ B) = y A ⊔ y B := by
  refine (eq_of_le_of_rk_le (sup_le (y.mono le_sup_left) (y.mono le_sup_right)) ?_).symm
  have p := excess_inf_sup_of_on_compl₂ (Class.top _) a (Class.top _) b
  have q := excess_inf_sup_of_on_compl₂ (Class.top _) (y.on a) (Class.top _) (y.on b)
  simp [exc] at p q ⊢; linarith

theorem point_pack_of (y : Galois.Point F Ω) {Φ : F.Sub (ι ⊕ α)} {A} (p : Φ ⊓ ker .snd = ⊥) (q : y Φ ⊓ ker .snd = ⊥) (e : rk (pack Φ A) = rk (pack (y Φ) (y A))) :
    y (pack Φ A) = pack (y Φ) (y A) := by
  have inj {L : Lin} [Tensor L] {Φ : L.Sub (ι ⊕ α)} (p : Φ ⊓ ker .snd = ⊥) (A) : rk (Φ ⊓ A.comap .fst) = rk (pack Φ A) := by
    rw [pack, ← rk_exact .snd (Φ ⊓ _), inf_right_comm, p]; simp
  have : y (Φ ⊓ A.comap .fst) = y Φ ⊓ (y A).comap .fst :=
    eq_of_le_of_rk_le (le_inf (y.mono inf_le_left) ((y.mono inf_le_right).trans (y.comap_le ..))) (by rw [y.rk_eq, inj p, inj q, e])
  exact (eq_of_le_of_rk_le (by rw [pack, ← this]; exact y.map_le ..) (by rw [y.rk_eq, e])).symm

theorem point_pack (y : Galois.Point F Ω) {Φ : F.Sub (ι ⊕ Unit)} {A} (p : IsPacking Φ) (q : IsPacking (y Φ)) (a : On S A) (o : On Sᶜ Φ) :
    y (pack Φ A) = pack (y Φ) (y A) :=
  point_pack_of y p.injective q.injective (by rw [p.rk_pack (On.indep_compl a o), q.rk_pack (On.indep_compl (y.on a) (y.on o)), y.rk_eq])

theorem dist_turn_eq {Θ : F.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) (A B : F.Sub ι) :
    dist (turn Θ A) B = rk A + rk B - 2 * rk (packAlong ι Θ) + 2 * exc (packAlong ι Θ) ((A.left Unit).prod B) := by
  have e : rk (turn Θ A ⊓ B) = rk (packAlong ι Θ ⊓ (A.left Unit).prod B) := by
    rw [turn, pack, ← map_inf_comap, inf_assoc]
    refine rk_map_eq fun x m b => ?_
    obtain ⟨u, v, rfl⟩ : ∃ u v, Sum.elim u v = x := ⟨_, _, Sum.elim_comp_inl_inr x⟩
    replace b : v = 0 := by simpa using b
    simp [b, ((p.along ι).zero_iff (mem_inf.1 m).1).2 b]
  rw [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm B, e, rk_turn p]; ring

theorem exists_words (A : F.Sub Unit) (C : k.Sub Unit) (m : ℕ) : ∃ (B : F.Sub Unit) (Z : ℕ → k.Sub Unit), Antitone Z ∧ sys ⊤ B = sys ⊤ A ^ m ∧
    ∀ {Ω : Lin} [Tensor Ω] (a : SitedFieldEmbedding k Ω) (b : Galois.Point F Ω),
      ∀ x, exc (a C) (b A) = x * exc ⊤ A → ∀ i, exc (a (Z i)) (b B) = binTail x m i * exc ⊤ A ^ m := by
  induction m with
  | zero =>
    refine ⟨⊥, fun i => if i = 0 then ⊤ else ⊥, antitone_nat_of_succ_le (by simp), rfl, fun a b x _ i => ?_⟩
    cases i <;> simp
  | succ m ih =>
    obtain ⟨B, Z, anti, e, h⟩ := ih
    obtain ⟨S, s, oB, oZ⟩ := Site.exists_large ((eventually_on B).and (eventually_countable_forall.2 fun i => eventually_on (Z i)))
    obtain ⟨g, oA, oC⟩ := Free.exists_off s A C
    refine ⟨B ⊔ perm g A, fun i => Z i ⊔ Z (i - 1) ⊓ perm g C, fun _ _ l => sup_le_sup (anti l) (inf_le_inf_right _ (anti (by omega))), ?_,
      fun a b x r i => ?_⟩
    · rw [pow_succ, ← e, ← sys_perm g ⊤ A, Lax.map_top, sys_mul (Class.top _) oB (Class.top _) oA, inf_idem]
    have h := h a b x r
    have p := excess_inf_sup_of_on_compl₂ (a.on (oZ i)) (b.on oB) (Class.top _) (b.on oA)
    have q := excess_inf_sup_of_on_compl₂ (a.on (oZ (i - 1))) (Class.sup _ (a.on (oZ i)) (b.on oB)) (a.on oC) (b.on oA)
    have l : a (Z i) ≤ a (Z (i - 1)) := a.mono (anti (by omega))
    have u : exc (a (Z (i - 1))) (a (Z i) ⊔ b B) = exc (a (Z (i - 1))) (b B) - exc (a (Z i)) (b B) := by
      simp only [exc, ← sup_assoc, sup_of_le_left l]; ring
    have v : exc (a (perm g C)) (b (perm g A)) = x * exc ⊤ A := by simpa using r
    have w : exc ⊤ (b (perm g A)) = exc ⊤ A := by simp [exc]
    have t : binTail x (m + 1) i = (1 - x) * binTail x m i + x * binTail x m (i - 1) := by cases i <;> simp [binTail_succ]
    rw [inf_top_eq, w, h] at p
    rw [u, v, h, h] at q
    rw [point_sup b oB oA, Hom.map_sup, Hom.map_inf, t]
    generalize exc ⊤ A = y at p q
    simp only [exc] at p q ⊢
    rw [sup_assoc _ (b B)] at q
    rw [sup_comm (a (Z i)), sup_assoc]
    linear_combination p + q

variable [Complete E] [Complete k] [Complete F]

section
variable {Λ : ℝ} [Complete Ω] [Complete Ω'] (h : IsFree j c a b) (h' : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), b' (c X) = a' (j X))
include h h'

theorem point_le_hull (p : 0 < Λ) (A : F.Sub ι) (C) : exc (a' C) (b' A) ≤ Λ * exc (a C) (b A) + rawHull c.range Λ ⊤ A / Λ := by
  have m := Maass.isMinimiser (k := c.range) (Class.top _) p.le A
  obtain ⟨R, e⟩ := c.range_apply.1 m.mem
  rw [← e] at m
  refine (excess_triangle₄ _ (b' (c R)) _).trans (add_le_add ?_ ((excess_point_le_excess ..).trans ((le_div_iff₀' p).2 (by simpa using m.mul_share_le))))
  grw [h', Emb.excess_hom_eq, ← a.excess_hom_eq, ← h.agree, (h.isMinimiser m).exc_le_mul_exc_sup (a.range_self C) le_top, ← le_sup_left]

theorem point_le_unit {A : F.Sub Unit} (z : ZeroEntropy c.range A) (C) : exc (a' C) (b' A) ≤ exc (a C) (b A) := by
  by_contra! l
  have top : exc (a' C) (b' A) ≤ exc ⊤ A := (excess_mono₃ le_top le_rfl).trans (by simp [exc])
  have pos : 0 < exc ⊤ A := by linarith [exc_nonneg (a C) (b A)]
  obtain ⟨x, ex⟩ : ∃ x, exc (a C) (b A) = x * exc ⊤ A := ⟨_, (div_mul_cancel₀ _ pos.ne').symm⟩
  obtain ⟨y, ey⟩ : ∃ y, exc (a' C) (b' A) = y * exc ⊤ A := ⟨_, (div_mul_cancel₀ _ pos.ne').symm⟩
  have x0 : 0 ≤ x := nonneg_of_mul_nonneg_left (ex ▸ exc_nonneg ..) pos
  have y1 : y ≤ 1 := by nlinarith
  obtain ⟨ε, p, lt⟩ := exists_pos_add_of_lt' (show x < (x + y) / 2 by nlinarith)
  have q : 1 < Real.exp (ε ^ 2) := Real.one_lt_exp_iff.2 (by positivity)
  have one := tendsto_binTail_one (p := y) (t := x + ε) (k := fun m => ⌈(x + ε) * m⌉₊) (by linarith) y1 (by linarith)
    (.of_forall fun m => (Nat.ceil_lt_add_one (by positivity)).le)
  refine absurd (le_of_tendsto_of_tendsto' one ((tendsto_pow_atTop_atTop_of_one_lt q).inv_tendsto_atTop.add (z q)) fun m => ?_) (by simp)
  obtain ⟨B, Z, -, e, w⟩ := exists_words A C m
  have key := point_le_hull h h' (Λ := Real.exp (ε ^ 2) ^ m) (by positivity) B (Z ⌈(x + ε) * m⌉₊)
  grw [show ∀ i, exc (a (Z i)) (b B) = _ from w a b.toPoint x ex, w a' b' y ey, binTail_hoeffding x0 (by linarith) p.le (Nat.le_ceil _)] at key
  refine le_of_mul_le_mul_right (key.trans_eq ?_) (pow_pos pos m)
  have r : exc ⊤ B = exc ⊤ A ^ m := by simpa using congrArg Sys.rank e
  rw [Pi.inv_apply, ← e, Sys.hull_sys, r, show -2 * ε ^ 2 * m = -((2 : ℕ) * (m * ε ^ 2)) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul, Real.exp_nat_mul]
  field_simp

theorem point_le [IsRich E] (z : ∀ A, ZeroEntropy c.range A) (A : F.Sub ι) (C) : exc (a' C) (b' A) ≤ exc (a C) (b A) := by
  cases isEmpty_or_nonempty ι
  · simp [show C = ⊥ from rk_eq_zero.1 (le_antisymm ((rk_mono le_top).trans (by simp)) (rk_nonneg C)), exc]
  obtain ⟨S, s, oA, oC⟩ := Site.exists_large ((eventually_on A).and (eventually_on C))
  obtain ⟨Φ, p, o⟩ : ∃ Φ : E.Sub (ι ⊕ Unit), IsPacking Φ ∧ On Sᶜ Φ :=
    let ⟨Φ, p, _⟩ := (IsRich.out (k := E)).packings ι
    let ⟨g, o⟩ := exists_on_compl s Φ
    ⟨_, p.perm g, o⟩
  have e := point_le_unit h h' (z (pack (c Φ) A)) (pack (j Φ) C)
  rw [point_pack b' (p.hom c.toHom) (h' Φ ▸ (p.hom j.toHom).hom a'.toHom) oA (c.on o)] at e
  simp only [Hom.map_pack, h.agree, h'] at e
  rwa [((p.hom j.toHom).hom a.toHom).excess_pack_eq_div_card (On.indep_compl (a.on oC) (a.on (j.on o))) (On.indep_compl (b.on oA) (a.on (j.on o))),
    ((p.hom j.toHom).hom a'.toHom).excess_pack_eq_div_card (On.indep_compl (a'.on oC) (a'.on (j.on o))) (On.indep_compl (b'.on oA) (a'.on (j.on o))),
    div_le_div_iff_of_pos_right (Nat.cast_pos.2 Nat.card_pos)] at e

theorem point_turn [IsRich E] (z : ∀ A, ZeroEntropy c.range A) {Θ} (p : IsPacking Θ) (A B : F.Sub ι) : dist (turn (a' Θ) (b' A)) (b' B) ≤ dist (turn (a Θ) (b A)) (b B) := by
  rw [dist_turn_eq (p.hom a'.toHom), dist_turn_eq (p.hom a.toHom), ← Hom.map_packAlong, ← Hom.map_packAlong]
  simpa [-Hom.map_packAlong] using point_le h h' z ((A.left Unit).prod B) (packAlong ι Θ)

end

theorem _root_.SteinbergForms.Canonical.TendsGeneric.tendsto [IsRich E] [Complete Ω] {coord : Λ → F.Sub Unit} {cm} {𝒞 : Filter Γ} (t : TendsGeneric c coord cm 𝒞)
    (z : ∀ A, ZeroEntropy c.range A) (h : IsFree j c a b) (l : α → Λ) (C) :
    Tendsto (fun γ => exc C (j (.pi fun i => cm γ (l i)))) 𝒞 (𝓝 (exc (a C) (b (.pi fun i => coord (l i))))) := by
  rw [← map_fst_prod 𝒞 (atTop : Filter ℕ), tendsto_map'_iff]
  refine (tendsto_iff_ultrafilter ..).2 fun 𝒲 le => ?_
  have := Unbounded.of_tendsto (tendsto_snd.mono_left le)
  obtain ⟨x, e, v⟩ := t.emb 𝒲 (tendsto_fst.mono_left le)
  have lim (l) : HasLim (K := fun _ => E) fun γ : Γ × ℕ => cm γ.1 l := let ⟨_, c, o⟩ := t.sites l; .of_on c fun _ => o _
  have h' := IsFree.upow j x e
  rw [le_antisymm (h'.generic h.agree z _ C) (h.generic h'.agree z _ C)]
  simpa [v, Function.comp_def] using tendsto_exc_ultralimit 𝒲 (fun _ => C) fun γ => j (.pi fun i => cm γ.1 (l i))

omit [Complete E] [Complete F] in
theorem _root_.SteinbergForms.Canonical.TendsGeneric.tendsto_rk {coord : Λ → F.Sub Unit} {cm} {𝒞 : Filter Γ} (t : TendsGeneric c coord cm 𝒞) (l) :
    Tendsto (fun γ => rk (cm γ l)) 𝒞 (𝓝 (rk (coord l))) := by
  rw [← map_fst_prod 𝒞 (atTop : Filter ℕ), tendsto_map'_iff]
  refine (tendsto_iff_ultrafilter ..).2 fun 𝒲 le => ?_
  have := Unbounded.of_tendsto (tendsto_snd.mono_left le)
  obtain ⟨x, -, v⟩ := t.emb 𝒲 (tendsto_fst.mono_left le)
  have : HasLim (K := fun _ => E) fun γ : Γ × ℕ => cm γ.1 l := let ⟨_, c, o⟩ := t.sites l; .of_on c fun _ => o _
  rw [← x.rk_eq, v]; exact tendsto_rk_ultralimit 𝒲 fun γ => cm γ.1 l

end SteinbergForms.Canonical.Types
