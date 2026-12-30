import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.Generators

noncomputable section
namespace FormsAsCovers.Rate.Match
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Laurent.Converse Lin.Sub Grand.Variety Sections
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped Pointwise

variable {k F K : Type} [OpField k] [OpField F] [OpField K] [Consts k F]

theorem Stage.exists_block (A : Stage F K) (G : Finset K) {m R : ℕ} {V B C : ℕ → Set F} {ζ : ℝ} (d : ℕ) (one : ∀ i < m, 1 ∈ V i) (hB : ∀ i < m, V i * B i ⊆ B (i + 1))
    (hC : ∀ i < m, C i ⊆ C (i + 1)) (m0 : 0 < m) (pos : 0 < ζ) (big : 2 * ((1 + 2 * G.card) * (Fintype.card A.Cell * ‖A.γ‖)) ≤ m * ζ) :
    ∃ i < m, ∃ port : Fin R ↪ Fin (2 * R), ∀ a, rk (A.code (C (i + 1)) (d + (A.J + (i * d + A.J)))) ≤ rk (A.code (C i) (A.J + (i * d + A.J))) + ζ ∧
      ∀ g ∈ G, letI Y := A.words ((port a + 1 : ℕ) : ℤ) (B i) (i * d) g; exc (times ((· ∘ Prod.snd) '' A.vals (V i) d) Y) Y ≤ ζ := by
  have sub (Λ g) {i} (l : i < m) : times ((· ∘ Prod.snd) '' A.vals (V i) d) (A.words Λ (B i) (i * d) g) ≤ A.words Λ (B (i + 1)) ((i + 1) * d) g :=
    Stage.times_words.trans (by unfold Stage.words Stage.vals; gcongr; exacts [hB i l, by linarith])
  have up (Λ g) {i} (l : i < m) := le_trans (le_times (by exact ⟨1, Stage.one_mem_vals (one i l), rfl⟩)) (sub Λ g l)
  have code {i} (l : i < m) := rk_mono (A.code_mono (hC i l) (show A.J + (i * d + A.J) ≤ A.J + ((i + 1) * d + A.J) by nlinarith))
  obtain ⟨i, l, port, h⟩ := exists_step (R := R)
    (fun a i => rk (A.code (C i) (A.J + (i * d + A.J))) + ∑ g ∈ G, rk (A.words ((a + 1 : ℕ) : ℤ) (B i) (i * d) g))
    (fun a i l => add_le_add (code l) (Finset.sum_le_sum fun g _ => rk_mono (up _ g l))) (fun a => by
      refine (sub_le_self _ (add_nonneg (rk_nonneg _) (Finset.sum_nonneg fun _ _ => rk_nonneg _))).trans
        ((add_le_add (rk_mono Stage.code_le) (Finset.sum_le_sum fun _ _ => rk_mono Stage.words_le)).trans (le_of_eq ?_))
      simp only [rk_pow, rk_line, Nat.card_eq_fintype_card, Fintype.card_prod Bool, Finset.sum_const]; simp; ring) m0 pos big
  refine ⟨i, l, port, fun a => ?_⟩
  replace h := h a
  generalize ((((port a).1 + 1 : ℕ) : ℤ) : K) = Λ at h ⊢
  refine ⟨?_, fun g m => ?_⟩
  · rw [show d + (A.J + (i * d + A.J)) = A.J + ((i + 1) * d + A.J) by ring]
    linarith [Finset.sum_le_sum fun g (_ : g ∈ G) => rk_mono (up Λ g l)]
  have := Finset.single_le_sum (fun g _ => sub_nonneg.2 (rk_mono (up Λ g l))) m
  rw [Finset.sum_sub_distrib] at this
  grw [sub Λ g l, excess_of_ge₂ (up Λ g l)]; linarith [code l]

theorem exists_products {m : ℕ} (V : Fin m → Set F) (one : ∀ i, 1 ∈ V i) (apart : Pairwise fun a b => V a ⊆ far (V b)) :
    ∃ B : ℕ → Set F, (∀ i, 1 ∈ B i ∧ B i ⊆ (List.ofFn V).prod) ∧ ∀ i : Fin m, B i ⊆ far (V i) ∧ V i * B i ⊆ B (i + 1) := by
  have unit {l : List (Set F)} (h : l ⊆ .ofFn V) : 1 ∈ l.prod :=
    List.prod_induction (1 ∈ ·) (fun _ _ a b => ⟨1, a, 1, b, mul_one 1⟩) rfl fun _ m => (List.forall_mem_ofFn_iff (P := (1 ∈ ·))).2 one _ (h m)
  refine ⟨fun i => ((List.ofFn V).take i).prod, fun i => ⟨unit (List.take_subset ..),
    (Set.subset_mul_left _ (unit (List.drop_subset i _))).trans (List.prod_take_mul_prod_drop ..).le⟩, fun i => ?_⟩
  have : ((List.ofFn V).take i).prod ⊆ far (V i) := List.prod_induction (· ⊆ (far (V i) : Set F)) (fun _ _ => Submonoid.mul_subset)
    (Set.one_subset.2 (one_mem _)) fun _ m => by
      obtain ⟨a, l, rfl⟩ := List.mem_take_iff_getElem.1 m
      rw [List.getElem_ofFn]; exact apart (Fin.ne_of_lt (lt_min_iff.1 l).1)
  refine ⟨this, ?_⟩
  dsimp only; rw [List.prod_take_succ _ _ (by simp), List.getElem_ofFn]
  rintro _ ⟨v, m, b, n, rfl⟩; exact ⟨b, n, v, m, (this n v m).commute⟩

theorem even_of_generic {j : k →ₒ K} {p : ℕ → F →ₒ K} (gen : IsGeneric j p) (n : ℕ) :
    Grand.Transport.Even k fun v : Fin n => ((toOp K).comp (p v)).toRingHom.comp ev := by
  have eq := @Grand.Transport.rankAt_eq F K _ _ p n
  refine ⟨fun {f g} v w ⟨T, a, b⟩ => ⟨even '' T, ((toOp K).comp (p v)).lies_iff.2 (QuaternionForms.lies_move even a),
    ((toOp K).comp (p w)).lies_iff.2 ((QuaternionForms.lies_move even b).mono (Set.image_compl_subset even.injective))⟩,
    fun f e => (eq f _).trans ((gen.even (f.image _) (by simpa)).trans (eq f _).symm), fun {V B Λ} f n l => ?_⟩
  have := gen.le (n.map (f := Fin.valEmbedding)) (f.image ev) l
  rw [← eq f, Finset.card_map, add_mul, inv_mul_eq_div, inv_mul_eq_div] at this
  exact (Grand.Transport.excess_ev f Λ).ge.trans this

def Sections.Family (S : Sections k F) (δ : ℝ) (e m : ℕ) (V Z : Set F) : Prop :=
  ∃ μ ≥ 1, ∃ (r : Ray k F e μ δ) (g : Fin m → Laurent.Sym), (Pairwise fun a b => (g a • ·) '' Z ⊆ far ((g b • ·) '' Z)) ∧ (∀ a, (g a • ·) '' Z ⊆ far r.prod) ∧
    S.Movable δ (⋃ i, (g i • ·) '' V) ∧ S.Movable δ r.prod ∧ excess k (e * μ) ((⋃ i, (g i • ·) '' V) * r.prod) ∅ ≤ δ

namespace Action
variable [Serves k F] {S : Sections k F} {j : k →ₒ K} (M : Action S j) {T : Set Site} (o : Lies T (M.π 1 1))

@[reducible] def sections : Sections k F where
  sec n := ((lying K (T ∪ .range even)).toAddSubgroup.comap (AddMonoidHom.mk' (fun s : S.sec n => M.π n s) fun s t => M.add s.2 t.2)).map (S.sec n).subtype
  const n a := ⟨⟨_, S.const n a⟩, by
    change M.π n _ ∈ lying K _
    induction n with
    | zero => exact M.const a ▸ (lies_ev _).mono Set.subset_union_right
    | succ n ih => simpa only [← M.mul (S.const n a) (one_mem S 1), mul_one] using mul_mem ih (o.mono Set.subset_union_left), rfl⟩
  mul := by
    rintro _ _ _ _ ⟨s, a, rfl⟩ ⟨t, b, rfl⟩
    exact ⟨⟨_, S.mul s.2 t.2⟩, show M.π _ _ ∈ lying K _ from M.mul s.2 t.2 ▸ (lying K _).mul_mem a b, rfl⟩
  copy g := by
    rintro n _ ⟨s, a, rfl⟩
    obtain ⟨_, ⟨τ, rfl⟩, -, e⟩ := Serves.out (K := k) g ∅ (fun _ => s.1) Set.countable_empty (by simp)
    refine ⟨⟨_, S.copy g s.2⟩, show M.π n (g • s.1) ∈ lying K _ from ?_, rfl⟩
    have l c : ev c ∈ lying K (T ∪ .range even) := (lies_ev c).mono Set.subset_union_right
    have m := M.mul_const (S.mul (S.const 0 τ) s.2) ↑τ⁻¹
    rw [M.mul (S.const 0 τ) s.2, M.const, show emb k F τ * s = g • s.1 * emb k F τ from e 0, mul_assoc, ← map_mul, τ.mul_inv, _root_.map_one, mul_one, zero_add] at m
    exact m ▸ mul_mem (mul_mem (l _) a) (l _)
  ξ := S.ξ

variable {M o} in
theorem mem_sections {n s} : s ∈ (M.sections o).sec n ↔ s ∈ S.sec n ∧ Lies (T ∪ .range even) (M.π n s) :=
  ⟨fun ⟨t, a, e⟩ => e ▸ ⟨t.2, a⟩, fun h => ⟨⟨s, h.1⟩, h.2, rfl⟩⟩

@[reducible] def restrict (l : T ⊆ M.T) (x : Lies T M.x) (y : Lies T M.y) : Action (M.sections o) j :=
  { M with
    T, free := M.free.trans (Set.sdiff_subset_sdiff_right l), subset := l.trans M.subset, lies_x := x, lies_y := y
    add := fun a b => M.add (mem_sections.1 a).1 (mem_sections.1 b).1
    mul := fun a b => M.mul (mem_sections.1 a).1 (mem_sections.1 b).1
    lies := fun a b => ((mem_sections.1 a).2.inter (M.lies (mem_sections.1 a).1 b)).mono fun _ h => h.1.imp_right fun e =>
      h.2.resolve_left fun m => Set.disjoint_left.1 disjoint_halves e (M.subset m)
    commute_x := fun a => M.commute_x (mem_sections.1 a).1
    commute_y := fun a => M.commute_y (mem_sections.1 a).1 }

end Action


set_option maxHeartbeats 1000000 in
theorem exists_matching_of_countable (H : ℝ) (e : ℕ) : ∃ c : ℕ, ∀ C ≥ 2, ∃ R ≤ 2 ^ C ^ c, ∀ {k F K : Type} [OpField k] [OpField F] [OpField K] [Consts k F] [HasPoints k F] [Algebra ℚ K]
    (j : k →ₒ K), RamanujanBound.HardWith (lin K) H → ∀ {α : Wild F K} {S : Sections k F} {M : Action S j} {J m m' : ℕ} {ε δ δ' d d' ζ ρ : ℝ}
    {N : Set (F × F)} {θ : F} {G : Finset K}, M.Steady α J ε → CompletesSampleToUnit k α ε d → S.Separates d' δ → M.T.Countable ∧ M.HasSmall δ (2 * ε + ε) → S.Moved δ' 1 N θ →
    S.Family δ' e m' (Prod.fst '' N) (Prod.fst '' N ∪ Prod.snd '' N) → 1 ∈ G → (∀ g ∈ G, M.IsEnd g) →
    d' ≤ d ∧ 0 < d ∧ 0 < δ' ∧ δ' ≤ ε ∧ δ' ≤ 1 / 4 ∧ 8 * δ' ≤ δ ∧ 0 < ζ → 0 < m ∧ m ≤ m' ∧ m ≤ J ∧ 4 * m ≤ C ∧ e + 1 ≤ C ∧ G.card + 1 ≤ C →
    8 * (e + 1) ≤ d * δ * ρ → 2 * ((1 + 2 * G.card) * ρ) ≤ m * ζ → ρ ≤ C * ζ →
    Nonempty (M.Matching (2 * R) J (Prod.snd '' N) G (6 * ζ + 144 * ε + 2 * ε) (6 * ζ)) := by
  obtain ⟨c, main⟩ := exists_blocks H e
  refine ⟨c, fun C C2 => (main C C2).imp fun R ⟨R0, le, blocks⟩ => ⟨le, ?_⟩⟩
  clear main
  rintro k F K _ _ _ _ _ _ j hard α S M J m m' ε δ δ' d d' ζ ρ N θ G steady dif sep ⟨cM, den⟩ mN rays one ends ⟨dd, d0, δ0, δε, δ4, δδ, ζ0⟩ ⟨m0, mm, mJ, mC, eC, GC⟩ hρ many fine
  classical
  have : NeZero m' := ⟨by omega⟩
  have first (g : Fin m' → Laurent.Sym) : 1 ∈ ⋃ i, (g i • ·) '' (Prod.fst '' N) := Set.mem_iUnion_of_mem 0 ⟨1, mN.one, smul_one _⟩
  have fZ := (mN.finite.image Prod.fst).union (mN.finite.image Prod.snd)
  obtain ⟨μ, μ1, r, g, apart, off, mO, mr, few⟩ := rays
  obtain ⟨n, n0, lo, hi⟩ : ∃ n : ℕ, 0 < n ∧ e * μ ≤ n ∧ n ≤ (e + 1) * μ :=
    ⟨⌊e * μ⌋₊ + 1, by simp, by simpa using (Nat.lt_floor_add_one _).le, by push_cast; linarith [Nat.floor_le (a := e * μ) (by positivity)]⟩
  replace few := (excess_mono lo le_rfl le_rfl).trans few
  obtain ⟨I, W, _, p, gen, ker⟩ := exists_points F j
  let _ : Algebra ℚ (Power K W) := algebraAlong ℚ (Power.diag W)
  have : CharZero (Op (lin (Power K W))) := charZero_of_injective_ringHom ((toOp _).toRingHom.comp (algebraMap ℚ _)).injective
  simp only [← map_ev (p _)] at ker
  let P : Points F (Power K W) j := ⟨Power.diag W, fun v => (p v).toRingHom.comp ev, fun v h => (p v).lies_iff.2 (QuaternionForms.lies_move even h), ker⟩
  obtain ⟨V, unit, pair, zero, sub, pigeon⟩ := blocks (q := 4 * m) (m := m) (Option (P.i '' G)) _ r (J / m) (hard.map (Power.diag W).toLin.toEmb)
    (even_of_generic gen n) n0 (by linarith) (hi.trans (by gcongr; exact mod_cast eC)) (by linarith)
    ((Grand.Transport.rankAt_eq p (finite_ray r) _).trans_le (gen.rankAt_le.trans (by
      have := (excess_mono le_rfl (Set.subset_mul_right _ (first g)) le_rfl).trans (few.trans δ4)
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin, Grand.Transport.excess_ev (finite_ray r)]; grw [this]; linarith)))
    (by omega) mC (by omega) (by rw [Fintype.card_option, ← Nat.card_eq_fintype_card]; grw [← GC, Nat.card_image_le G.finite_toSet]; simp)
  clear blocks
  obtain ⟨B, part, next⟩ := exists_products V unit pair
  have Vr : (List.ofFn V).prod ⊆ r.prod := (Set.subset_mul_left _ (r.one_mem _)).trans sub
  have Br i : B i ⊆ r.prod := (part i).2.trans Vr
  replace Vr i : V i ⊆ r.prod := ((Set.subset_mul_left _ (part _).1).trans (next i).2).trans (Br _)
  have Ur : r.V (0, 0) ⊆ r.prod := (Set.subset_mul_right _ ((part 0).2 (part 0).1)).trans sub
  obtain ⟨Γ, eU, oΓ, light⟩ := exists_gens (Z := (⋃ i, V i) ∪ ⋃ i, (g i • ·) '' (Prod.fst '' N ∪ Prod.snd '' N)) cM steady dif sep dd d0 (by linarith) (by linarith)
    (mr.mono Ur (r.one_mem _)) μ1 (by simpa using r.rich (l := 0) (k := 0) one_pos)
    ((Set.finite_iUnion fun i => (finite_ray r).subset (Vr i)).union (Set.finite_iUnion fun _ => fZ.image _)) (by
      rintro f m z (⟨_, ⟨i, rfl⟩, n⟩ | ⟨_, ⟨i, rfl⟩, n⟩); exacts [(zero i z n f m).symm, (off i n f (Ur m)).symm])
  let A := P.stage n (4 * m * (J / m + 1)) Γ
  have dJ := Nat.mul_div_le J m
  have size : Fintype.card A.Cell * ‖A.γ‖ ≤ ρ := by
    have δ0 : 0 < δ := by linarith
    have a : (Fintype.card A.Cell : ℝ) ≤ n * (8 * (J + 1)) := by norm_cast; simp only [A, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; gcongr _ * ?_; nlinarith
    refine le_of_mul_le_mul_left (le_trans ?_ hρ) (by positivity)
    grw [a, hi, show ‖A.γ‖ = ‖Γ.γ‖ from P.i.rank_map _, ← mul_one (8 * (e + 1) : ℝ), ← mul_le_mul_of_nonneg_left light (by positivity)]; linarith
  let O (i : ℕ) := insert 1 (⋃ a : Fin m', ⋃ _ : a < i, (g a • ·) '' (Prod.fst '' N))
  have Osub i : O i ⊆ ⋃ a, (g a • ·) '' (Prod.fst '' N) := Set.insert_subset (first g) (Set.iUnion₂_subset_iUnion ..)
  have Oup i : O i ⊆ O (i + 1) := Set.insert_subset_insert (Set.iUnion₂_mono' fun a l => ⟨a, by omega, le_rfl⟩)
  obtain ⟨i, l, port, good⟩ := A.exists_block (G.image P.i) (R := R) (V := fun i => if h : i < m then V ⟨i, h⟩ else 1) (B := B) (C := fun i => O i * (B i * Prod.fst '' Γ.U))
    (J / m) (fun i l => by simpa [l] using unit _) (fun i l => by simpa only [l, dite_true] using (next ⟨i, l⟩).2)
    (fun i l => Set.mul_subset_mul (Oup i) (Set.mul_subset_mul_right ((Set.subset_mul_right _ (unit _)).trans (next ⟨i, l⟩).2))) m0 ζ0
    (by grw [size, Finset.card_image_le]; exacts [many, le_trans (by positivity) size])
  simp only [l, dite_true] at good
  let a : Fin m' := ⟨i, by omega⟩
  have Oin {f} (h : f ∈ O i) : ∃ b, f ∈ (g b • ·) '' (Prod.fst '' N ∪ Prod.snd '' N) := (Set.mem_iUnion.1 (Osub i h)).imp fun _ h => Set.image_mono Set.subset_union_left h
  obtain ⟨T, C', c, cC, oC, cT, new, mc, old, big, ⟨res⟩⟩ := P.exists_result Γ steady den n0 cM (b := i * (J / m)) (d := J / m) (z := 4 * m * (J / m + 1)) (η := 1 / C) port
    (mr.mono (Vr ⟨i, l⟩) (unit _)) (mr.mono (Br i) (part i).1) (mO.mono (Osub i) (.inl rfl)) (mN.copy (g a)) δ0 δε δδ (by nlinarith [Nat.zero_le (J / m)])
    (by nlinarith [Nat.lt_mul_div_succ J m0]) (((finite_ray r).subset (Vr ⟨i, l⟩)).union (fZ.image (g a • ·))) Set.subset_union_left
    (Set.image_subset_iff.2 fun t m => ⟨.inr ⟨_, .inl ⟨t, m, rfl⟩, rfl⟩, .inr ⟨_, .inr ⟨t, m, rfl⟩, rfl⟩⟩)
    (Set.insert_subset (one_mem _) (Set.iUnion₂_subset fun b lt => (Set.image_mono Set.subset_union_left).trans fun f m z =>
      Or.rec (fun n => off b m z (Vr _ n)) (apart (Fin.ne_of_lt (b := a) lt) m z)))
    (by
      rintro f m z ((n | n) | n)
      exacts [(next ⟨i, l⟩).1 m z n, (off a n f (Br i m)).symm, (Oin n).elim fun b n => (off b n f (Br i m)).symm])
    (by
      rintro f (((n | n) | n) | n)
      exacts [oΓ f (.inl (Set.mem_iUnion_of_mem _ n)), oΓ f (.inr (Set.mem_iUnion_of_mem _ n)), oΓ f (.inr (Set.mem_iUnion.2 (Oin n))),
        List.prod_induction (· ⊆ ((lying F Γ.Aᶜ).toSubmonoid : Set F)) (fun _ _ => Submonoid.mul_subset) (Set.one_subset.2 (one_mem _))
          (List.forall_mem_ofFn_iff.2 fun i f n => oΓ f (.inl (Set.mem_iUnion_of_mem i n))) ((part i).2 n)])
    G.finite_toSet one ends (All := O (i + 1) * (B (i + 1) * Prod.fst '' Γ.U))
    (Set.mul_subset_mul (Set.union_subset (Oup i) (by rintro _ ⟨_, ⟨t, m, rfl⟩, rfl⟩; exact .inr (Set.mem_iUnion₂.2 ⟨a, i.lt_succ_self, _, ⟨t, m, rfl⟩, rfl⟩)))
      (Set.mul_subset_mul_right (next ⟨i, l⟩).2))
    (by grw [Osub, eU, (part _).2, sub, few]) (good ⟨0, R0⟩).1 (fun a g m => (good a).2 _ (Finset.mem_image_of_mem _ m))
    ((pigeon ⟨i, l⟩).pigeons fun f m => ⟨_, ⟨(f.1, f.2 0), ⟨m.1, m.2 0⟩, rfl⟩, funext fun v => by simp [Grand.Transport.onGrid, Stage.val, P]⟩)
    (by rw [one_div, inv_mul_le_iff₀ (by positivity)]; exact size.trans fine)
  obtain ⟨res⟩ := res.descend (η' := 6 * ζ + 144 * ε) (ζ' := 6 * ζ) ((mN.finite.image _).image _) G.finite_toSet
    ((cM.union (cC.image _)).union (cT.image _)) (cT.image _) (by linarith) (by linarith)
  exact res.matching cM mN oC cT new mc old (by have := steady.le_norm (by simp) mc J.zero_le; rw [pow_zero, mul_one] at this; linarith) ends

theorem exists_matching (H : ℝ) (e : ℕ) : ∃ c : ℕ, ∀ C ≥ 2, ∃ R ≤ 2 ^ C ^ c, ∀ {k F K : Type} [OpField k] [OpField F] [OpField K] [Consts k F] [HasPoints k F] [Algebra ℚ K]
    (j : k →ₒ K), RamanujanBound.HardWith (lin K) H → ∀ {α : Wild F K} {S : Sections k F} {M : Action S j} {J m m' : ℕ} {ε δ δ' d d' ζ ρ : ℝ}
    {N : Set (F × F)} {θ : F} {G : Finset K}, M.Steady α J ε → CompletesSampleToUnit k α ε d → S.Separates d' δ → S.HasDenominators ε δ → S.Moved δ' 1 N θ →
    (∀ g : Fin m' → Laurent.Sym, S.HasRay δ' e (⋃ i, (g i • ·) '' (Prod.fst '' N))) → 1 ∈ G → (∀ g ∈ G, M.IsEnd g) →
    d' ≤ d ∧ 0 < d ∧ 0 < δ' ∧ δ' ≤ ε ∧ δ' ≤ 1 / 4 ∧ 8 * δ' ≤ δ ∧ 0 < ζ → 0 < m ∧ m ≤ m' ∧ m ≤ J ∧ 4 * m ≤ C ∧ e + 1 ≤ C ∧ G.card + 1 ≤ C →
    8 * (e + 1) ≤ d * δ * ρ → 2 * ((1 + 2 * G.card) * ρ) ≤ m * ζ → ρ ≤ C * ζ →
    Nonempty (M.Matching (2 * R) J (Prod.snd '' N) G (6 * ζ + 144 * ε + 2 * ε) (6 * ζ)) := by
  refine (exists_matching_of_countable H e).imp fun c h C l => (h C l).imp fun R ⟨le, main⟩ => ⟨le, ?_⟩
  intro k F K _ _ _ _ _ _ j hard α S M J m m' ε δ δ' d d' ζ ρ N θ G steady dif sep den mN rays one ends a b hρ many fine
  have : NeZero m' := ⟨by omega⟩
  obtain ⟨μ, μ1, r, g, apart, off, ⟨U, u, mU, eU⟩, ⟨V, v, mV, eV⟩, few⟩ :=
    exists_family mN.one Set.subset_union_left ((mN.finite.image Prod.fst).union (mN.finite.image Prod.snd)) rays
  let Z : Set K := insert (M.π 1 1) (insert M.x (insert M.y (G ∪ (M.π 1 ·.2) '' (N ∪ U ∪ V))))
  have : Finite Z := ((((G.finite_toSet.union (((mN.finite.union mU.finite).union mV.finite).image _)).insert _).insert _).insert _).to_subtype
  obtain ⟨T, cT, o⟩ := exists_lies (Subtype.val : Z → K)
  have on {z} (m : z ∈ Z) (l : Lies M.T z) : Lies (T ∩ M.T) z := (o.apply ⟨z, m⟩).inter l
  have o₁ := on (.inl rfl) (by simpa using M.lies (A := ∅) (Action.one_mem S 1) (lying F _).one_mem)
  have moved {W θ} (h : S.Moved δ' 1 W θ) (l : W ⊆ N ∪ U ∪ V) : (M.sections o₁).Moved δ' 1 W θ := ⟨h.finite, h.one, h.unit, fun t m => Action.mem_sections.2
    ⟨h.mem t m, ((o.apply ⟨_, .inr (.inr (.inr (.inr ⟨t, l m, rfl⟩)))⟩).inter (M.lies (h.mem t m) (Nominal.lies _))).mono (by rw [Set.image_univ]; grind)⟩, h.near⟩
  have sub {n s} (m : s ∈ (M.sections o₁).sec n) := (Action.mem_sections.1 m).1
  obtain ⟨X⟩ := main j hard (M := M.restrict o₁ Set.inter_subset_right (on (.inr (.inl rfl)) M.lies_x) (on (.inr (.inr (.inl rfl))) M.lies_y)) (J := J) (m' := m')
    (fun κ _ s i c m => steady κ s i c fun a => (m a).imp_left sub) dif (fun V f l => sep V f fun _ m => sub (l m))
    ⟨cT.mono Set.inter_subset_left, fun _ _ _ _ m A _ => steady.exists_small den (fun a => sub (m a)) A⟩ (moved mN fun _ m => .inl (.inl m))
    ⟨μ, μ1, r, g, apart, off, ⟨U, u, moved mU fun _ m => .inl (.inr m), eU⟩, ⟨V, v, moved mV fun _ => .inr, eV⟩, few⟩ one
    (fun g m => ⟨on (.inr (.inr (.inr (.inl m)))) (ends g m).lies, (ends g m).x, (ends g m).y, fun s => (ends g m).π (sub s)⟩) a b hρ many fine
  exact ⟨X.toMeans, X.X, X.lies, X.on, X.onto, X.graph, X.keeps⟩

theorem hasMatchings (H : ℝ) : HasMatchings H := by
  intro η pos
  obtain ⟨d, d0, ed⟩ : ∃ d > 0, η / 200 / 3 = d := ⟨_, by positivity, rfl⟩
  refine ⟨min (η / 200) d, by positivity, fun δ δ0 => ⟨min (η / 200) (min (1 / 4) (δ / 8)), by positivity, fun e => ?_⟩⟩
  obtain ⟨c, main⟩ := exists_matching H e
  obtain ⟨⟨ρ, hρ⟩, a, ha⟩ := And.intro (exists_nat_gt (8 * (e + 1) / (d * δ))) (exists_nat_gt (max 6 (200 / η)))
  rw [max_lt_iff] at ha
  have ρ0 : 0 < ρ := mod_cast lt_trans (by positivity) hρ (a := (0 : ℝ))
  have a0 : 0 < a := mod_cast lt_trans (by simp) ha.1 (a := (0 : ℝ))
  let m (l : ℕ) := 2 * (2 * l + 3) * (ρ * (a * l))
  let C (l : ℕ) := 4 * m l + e + l + 2
  obtain ⟨E, bound⟩ : Poly fun l => C l ^ c + 1 + m l := by unfold C m; fun_prop
  refine ⟨E, ?_⟩
  intro k F K _ _ _ _ _ _ j α hard dif S den sep l l2 J big M steady N fN one rays b move G few ends
  replace dif : CompletesSampleToUnit k α (η / 200) d := ed ▸ dif _ (by positivity)
  classical
  obtain ⟨⟨R, le, main⟩, ⟨θ, moved⟩, g, eq⟩ := And.intro (main (C l) (by simp [C])) (And.intro (move.moved fN one) (exists_move_on even fN.countable))
  replace bound : C l ^ c + 1 + m l ≤ l ^ E := bound l l2
  replace few := (G.card_insert_le 1).trans (Nat.succ_le_succ few)
  have ε := min_le_left (η / 200) d
  have := (l ^ E).lt_two_pow_self
  obtain ⟨X⟩ := main j hard (ε := η / 200) (m := m l) (ζ := 1 / (a * l)) (ρ := ρ) (G := insert 1 G) (M := M) (J := J)
    (fun κ _ s i c m u => le_trans (by linarith) (steady κ s i c m u)) dif sep
    (fun N y p q => let ⟨σ, m, l, b, n, c, s, h⟩ := den N y p q; ⟨σ, m, by linarith, b, n, c, s.trans ε, h⟩) moved
    (fun f => by
      convert rays (f · * g) using 3 with i
      simp only [Set.image_image]; exact Set.image_congr fun s m => by rw [mul_smul, ← eq s m]; rfl)
    (by simp) (Finset.forall_mem_insert .. |>.2 ⟨⟨(lying K _).one_mem, .one_left _, .one_left _, fun _ => .one_left _⟩, ends⟩)
    ⟨by simp, d0, by positivity, by simp, by simp, by grw [min_le_right, min_le_right]; linarith, by positivity⟩
    ⟨by positivity, by omega, by omega, by simp only [C]; omega⟩ ((div_le_iff₀' (by positivity)).1 hρ.le)
    (by grw [few]; unfold m; push_cast; field_simp; linarith)
    (by rw [mul_one_div, le_div_iff₀ (by positivity)]; norm_cast; unfold C m; nlinarith [Nat.zero_le (l * (ρ * (a * l)))])
  have l1 : (1 : ℝ) ≤ l := mod_cast by omega
  have small : 6 * (1 / (a * l)) + 144 * (η / 200) + 2 * (η / 200) ≤ η := by grw [← l1, ← ha.2]; field_simp; linarith
  refine ⟨⟨X.Λ, X.T, X.disjoint, fun b => (X.subset b).trans (Finset.Icc_subset_Icc_right ?_), X.root⟩, X.X, X.lies, X.on,
    fun b => le_trans (by linarith) (X.onto b), ?_, fun g m => (X.keeps g (Finset.mem_insert_of_mem m)).trans (by grw [← ha.1]; field_simp; rfl)⟩
  · grw [le, ← pow_succ']; exact Nat.pow_le_pow_right two_pos (by omega)
  simpa only [Set.image_image] using X.graph.trans (add_le_add le_rfl small)

end FormsAsCovers.Rate.Match
