import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.FormAction

noncomputable section
namespace SteinbergForms.Twigs.Stage.Roots
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open GaussianFoundations.Laurent (Op)

variable {G : DimGroup} {ι I a α : Type} [Fintype ι] [DecidableEq ι] [Countable I] [Fintype a] [Fintype α] {X : Stage G ι} {U V : Set Site} {R : X.Roots}
  {π : I → Op X.Big} {M : a → X.Root}

theorem exists_stars (M : a → X.Root) (u : U.Countable) : ∃ (n : ℕ) (s : a → X.Star ι), ∀ p, root n + (s p).width = (M p).width ∧ Disjoint U (s p).pad.sites := by
  obtain ⟨n, h⟩ := (eventually_all.2 fun p => eventually_all.2 fun j => eventually_all.2 fun k =>
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const ((M p).width_pos j k)).exists
  choose s w d using fun p => X.exists_wide (w := (M p).width - root n) (sub_nonneg.2 (h p)) u
  exact ⟨n, s, fun p => ⟨by simp [w], d p⟩⟩

variable (R) in
theorem exists_merges {n} {s : a → X.Star ι} (u : U.Countable) (v : V.Countable) (d : ∀ p, Disjoint U (M p).sites)
    (h : ∀ p, root n + (s p).width = (M p).width ∧ Disjoint U (s p).pad.sites) : ∃ g W c', (X.const c' ∧ On W c') ∧ 0 < rk c' ∧ Disjoint W ((R n).move g).sites ∧
      Disjoint (U ∪ V) (W ∪ ((R n).move g).sites) ∧ ∀ p, ∃ (c : _) (κ : Type) (_ : Fintype κ) (x : κ → _), Merges U W (M p) ((R n).move g) (s p) x c c' := by
  have all := (u.union v).union (Set.countable_iUnion fun p => (M p).countable.union (s p).pad.countable)
  obtain ⟨g, dg⟩ := (R n).exists_move all
  let N (p : Option a) := p.elim (R n) M
  obtain ⟨r, z, l⟩ := (eventually_all.2 fun p => eventually_le_nhds (N p).unit_pos).exists_gt
  obtain ⟨W, w, dw, c, k⟩ := X.exists_ranks (((R n).move g).countable.union all) (r := fun p => r / (N p).unit) fun p =>
    ⟨(div_pos z (N p).unit_pos).le, (div_le_one (N p).unit_pos).2 (l p)⟩
  simp only [Set.disjoint_union_right, Set.disjoint_iUnion_right] at dg dw
  have e (p) : rk (c p) * (N p).unit = r := by rw [(k p).2, div_mul_cancel₀ _ (N p).unit_pos.ne']
  refine ⟨g, W, _, (k none).1, (k none).2 ▸ div_pos z (N _).unit_pos, dw.1, by sites [dg.1.1, dg.1.2, dw.2.1.1, dw.2.1.2], fun p => ?_⟩
  obtain ⟨κ, _, x, m, l⟩ := (s p).exists_widthVolume_le_len_row ((R n).move g)
  have wd : ((R n).move g).width + (s p).width = _ := R.width n ▸ (h p).1
  exact ⟨c p, κ, ‹_›, x, wd, m, wd ▸ l, ⟨u, w⟩, (dg.2 p).2, ⟨by sites [d p, (h p).2, dg.1.1, dw.2.1.1], by sites [dw.1, (dw.2.2 p).1, (dw.2.2 p).2]⟩,
    ⟨(k _).1, (k _).1⟩, (e p).trans (e none).symm⟩

namespace Forms
variable (𝒜 : R.Forms) (L : a → 𝒜.Line)

variable (U) in
def between (p q : a) : Set (Op X.Big) := {f | f ∈ 𝒜.Hom (L p) (L q) ∧ On U f.graph}

variable (U π M) in
structure Maps where
  scale : ℝ
  coeff : a → X.Big.Sub Unit
  map : a → a → Op X.Big → Op X.Big
  scale_pos : 0 < scale
  const_coeff (p : a) : X.const (coeff p) ∧ On (U ∪ (M p).sites)ᶜ (coeff p)
  rk_coeff (p : a) : rk (coeff p) * (M p).unit = scale
  range_one (p : a) : (map p p 1).range = coeff p ⊓ (M p).space
  const (p q f) : X.const (map p q f).graph
  off {p q : a} {V : Set Site} : V ⊆ U → Disjoint V (𝒜.sites (L p) ∪ 𝒜.sites (L q)) → ∀ f ∈ 𝒜.between U L p q, On Vᶜ f.graph → On Vᶜ (map p q f).graph
  map_add {p q : a} : ∀ f ∈ 𝒜.between U L p q, ∀ g ∈ 𝒜.between U L p q, map p q (f + g) = map p q f + map p q g
  map_mul {p q r : a} : ∀ f ∈ 𝒜.between U L p q, ∀ g ∈ 𝒜.between U L q r, map p r (g * f) = map q r g * map p q f
  map_const {p : a} {c : Op X.Big} : X.const c.graph → On (U \ 𝒜.sites (L p)) c.graph → map p p c = c * map p p 1
  rk_eq {b c : Type} [Fintype b] [Fintype c] (p : c → a) (q : b → a) (f : Matrix b c (Op X.Big)) : (∀ i j, f i j ∈ 𝒜.between U L (p j) (q i)) →
    marking₂ (.of fun i j => map (p j) (q i) (f i j)) = scale * 𝒜.len (L ∘ p) f
  test {p q : a} {k : I} : On (U \ 𝒜.sites (L q)) (π k).graph → ∀ f ∈ 𝒜.between U L p q, π k * f = 0 ↔ (map p q f).range ≤ (M q).Γ (π k).ker
  keeps {p q : a} {k : I} : On (U \ (𝒜.sites (L p) ∪ 𝒜.sites (L q))) (π k).graph → ∀ f ∈ 𝒜.between U L p q, Commute (π k) f →
    (mat (row fun _ : Unit => map p q f)).image (coeff p ⊓ (M p).space ⊓ (M p).Γ (π k).ker) ≤ (M q).Γ (π k).ker

theorem nonempty_maps (u : U.Countable) (h : ∀ p, 𝒜.IsLine (L p) ∧ 𝒜.sites (L p) ⊆ U) (d : ∀ p, Disjoint U (M p).sites)
    (w : ∀ p j k, (M p).width j k = 𝒜.width (L p) (j, k)) (hπ : ∀ k, X.field (π k).graph ∧ On U (π k).graph) : Nonempty (𝒜.Maps U π M L) := by
  obtain ⟨n, s, hs⟩ := exists_stars M u
  obtain ⟨v, ov, hom, len⟩ := 𝒜.exists_narrow (n := n) u h (hs · |>.2) fun p => funext fun k => by rw [← w, ← (hs p).1]; rfl
  obtain ⟨Z, z, oz⟩ := exists_on_family (v · |>.1.graph)
  obtain ⟨g, W, c', hc, pos, dw, du, k⟩ := R.exists_merges u z d hs
  have ln {a b} [Fintype a] [Fintype b] (f : Matrix a b _) := (R n).len_move g f
  generalize (R n).move g = T at *
  choose c κ _ x k using k
  choose A root space mem gen using fun p => (k p).exists_model 𝒜.hasIsos hπ
  have ox (p q) : On (U ∪ W ∪ T.sites)ᶜ ((A p).x q).graph := by sites [Star.on (mem p q), (k p).apart, (k p).off.1, (k p).off.2]
  have of {p q V f} (l : V ⊆ U) (d : Disjoint V (𝒜.sites (L p) ∪ 𝒜.sites (L q))) (m : f ∈ 𝒜.between U L p q) (o : On Vᶜ f.graph) (r) :
      On (V ∪ W ∪ T.sites)ᶜ (v q * f * (v p)⁻¹.1 * (A p).x r).graph :=
    op_mul (op_mul (op_mul (On.mono (On.inter (ov q) (oz q)) (by sites)) (On.mono (On.inter m.2 o) (by sites)))
      (op_inv (On.mono (On.inter (ov p) (oz p)) (by sites)))) (by sites [ox p r])
  have of' {p q f} (m : f ∈ 𝒜.between U L p q) (r) := Set.empty_union W ▸ of (Set.empty_subset _) (by simp) m (by simp) r
  have ex {p q V f} (l : V ⊆ U) (d) (m : f ∈ 𝒜.between U L p q) (o) := Model.exists_acts (B := A q) (u.mono l) l (fun r => by sites [ox q r]) (of l d m o) hc (by sites) dw
    ((ln _).trans_le ((𝒜.mem_hom (hom p q f m.1 m.2) n (Sum.rec (.inr <| mem q ·) (fun r => .inl ⟨_, mem p r, rfl⟩) ·)).trans ((hs q).1 ▸ gen q)))
  have (p q : a) (f : Op X.Big) : ∃ g : Op X.Big, X.const g.graph ∧ (f ∈ 𝒜.between U L p q → (A p).Acts (A q) (v q * f * (v p)⁻¹.1) g) := by
    by_cases m : f ∈ 𝒜.between U L p q
    exacts [(ex (Set.empty_subset _) (by simp) m (by simp)).imp fun _ h => ⟨h.2.1, fun _ => h.1⟩, ⟨0, op_zero, (absurd · m)⟩]
  choose map const acts using this
  have fix {p} {c : Op X.Big} (k : X.const c.graph) (o : On (U \ 𝒜.sites (L p)) c.graph) : (A p).Acts (A p) c (map p p c) := by
    simpa [← (commute o (ov p)).eq] using acts p p c ⟨𝒜.const_mem (h p).1 (𝒜.const_eq ▸ k) (by sites), by sites⟩
  have one (p) := fix (p := p) op_one op_one
  refine ⟨_, c, map, mul_pos pos T.unit_pos, fun p => ⟨(k p).const.1.1, by sites [(k p).const.1.2, (k p).off.2]⟩, (k · |>.rk_eq),
    fun p => by rw [(one p).range_one, space, inf_comm], const, fun l d f m o => have ⟨_, h, _, o⟩ := ex l d m o; h.unique (acts _ _ _ m) ▸ o,
    fun f m g n => (acts _ _ _ ⟨add_mem m.1 n.1, op_add m.2 n.2⟩).unique (by simpa only [mul_add, add_mul] using (acts _ _ _ m).add (acts _ _ _ n)),
    fun f m g n => (acts _ _ _ ⟨𝒜.comp_mem n.1 m.1, op_mul n.2 m.2⟩).unique (by simpa [mul_assoc] using (acts _ _ _ n).mul (acts _ _ _ m)),
    fun {p _} i o => (fix i o).unique ((one p).const i (by sites) (by sites) (by rw [space]; sites [(M p).on_space, (k p).const.1.2, d p]) fun r => by sites [ox p r]),
    fun p q f m => ?_, fun {p q j} o f m => ?_, fun {p q j} o f m e => Lin.Map.image_le_iff.2 fun y ⟨i, n⟩ => ?_⟩
  · rw [Model.matrixRank_eq (f := .of fun i j => (v (q i)).1 * f i j * (v (p j))⁻¹.1) (g := .of fun i j => map (p j) (q i) (f i j))
      (fun i j => acts _ _ _ (m i j)) (fun i j => of' (m i j)) hc.2 dw, ln,
      len m fun j => ⟨mem _, (hs _).1 ▸ (gen _).trans_eq (ln _)⟩]; rfl
  · have e : π j * f = 0 ↔ π j * (v q * f * (v p)⁻¹.1) = 0 := by rw [← mul_assoc, (commute o (ov q)).left_comm]; simp
    have r (y) : (fun _ => map p q f y) ∈ (M q).Γ (π j).ker ↔ (π j * (v q * f * (v p)⁻¹.1)) • (A p).val y = 0 := by
      rw [← root, (A q).mem_Γ _ (acts _ _ _ m y).1, (acts _ _ _ m y).2, ← mul_smul]
    refine e.trans ⟨fun e y n => ?_, fun l => Model.eq_zero (mem p) ((k p).width ▸ gen p) (fun r => by rw [mul_assoc (π j)]; exact op_mul (by sites) (of' m r)) hc.2 pos dw
      fun y => (r y).1 (l (by simp))⟩
    obtain ⟨t, n⟩ := Op.mem_range.1 n
    simpa only [n] using (r t).2 (by rw [e, zero_smul])
  replace e := ((commute (by sites) (ov q)).mul_right e).mul_right (commute (by sites) (op_inv (ov p)))
  rw [← root] at n ⊢
  simpa using ((A q).mem_Γ j (acts _ _ _ m (y ())).1).2 (by
    rw [(acts _ _ _ m _).2, ← mul_smul, e, mul_smul _ (π j), ((A p).mem_Γ j (space p ▸ ⟨i.2, i.1⟩)).1 n, smul_zero])

theorem exists_spans {L} {M : X.Root} {π : Op X.Big} {ε : ℝ} (l : 𝒜.IsLine L) (u : U.Countable) (d : Disjoint U (𝒜.sites L ∪ M.sites))
    (w : ∀ j k, M.width j k = 𝒜.width L (j, k)) (f : X.field π.graph) (o : On U π.graph) (p : 0 < ε) : ∃ (n : ℕ) (E : 𝒜.Line) (h : Fin n → Op X.Big),
      𝒜.IsLine E ∧ (∀ k, h k ∈ 𝒜.Hom E L ∧ π * h k = 0) ∧ rk (M.Γ π.ker) / M.unit - ε ≤ 𝒜.len (fun _ => E) (row h) := by
  obtain ⟨n, s, hs⟩ := exists_stars (fun _ : Unit => M) u
  obtain ⟨g, W, c', hc, pos, dw, -, k⟩ := R.exists_merges u u (fun _ => by sites) hs
  obtain ⟨c, κ, _, x, k⟩ := k ()
  obtain ⟨θ, -, -, im, test⟩ := k.exists_map (π := ![π, 1]) 𝒜.hasIsos (by simp [f, o]) ⟨1, rfl⟩
  have eq : exc ((M.space ⊓ c).pow Unit) (M.Γ (mat (row fun _ : Unit => π)).ker) = exc ((((R n).move g).space ⊓ c').pow κ) (((R n).move g).null (π * x ·)) := by
    rw [pow_unit, ker_mat_unit, ← im, ← excess_preimage₃, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
    congr 2
    exact Lin.Sub.ext fun t => and_congr_right fun m => Lin.Map.mem_preimage.trans (test 0 t m)
  obtain ⟨o₁, o₂⟩ := k.off
  rw [M.quotRank_pow_gamma_ker_eq_mul (f := row fun _ : Unit => π) (fun _ _ => o) (by sites) (by sites [k.const.1.2]),
    Root.quotRank_pow_gamma_ker_eq_mul _ (f := row (π * x ·)) (fun _ q => op_mul (On.inl o) (On.inr (Star.on (k.mem q))))
    (by sites [k.apart]) (by sites [hc.2]), k.rk_eq, mul_right_inj' (mul_pos pos (Root.unit_pos _)).ne', Root.len_move] at eq
  obtain ⟨t, wt, dt⟩ := X.exists_wide (fun j => (root_pos n j).le) (u.union (s ()).pad.countable)
  have l' := 𝒜.isLine_mul.2 ⟨𝒜.isLine (s ()), 𝒜.isLine t, by simp only [𝒜.sites_of]; sites⟩
  have w' : 𝒜.width (𝒜.of (s ()) * 𝒜.of t) = fun k => M.width k.1 k.2 := by rw [𝒜.width_mul, 𝒜.width_of, 𝒜.width_of, ← (hs ()).1, wt, add_comm]; rfl
  obtain ⟨r, E, h, e, m, le⟩ := 𝒜.spans l' f ε p
  obtain ⟨v, i, -, ov⟩ := exists_iso _ l' l (w'.trans (funext fun _ => w ..)) u (by simp only [𝒜.sites_mul, 𝒜.sites_of]; sites)
  refine ⟨r, E, (v * h ·), e, fun k => ⟨𝒜.comp_mem i (m k).1, by rw [(commute o ov).left_comm, (m k).2, mul_zero]⟩, ?_⟩
  have one := 𝒜.const_mem e op_one op_one
  have e₁ := len_conj _ (f := row h) (u := 1) (v := fun _ => v) (fun _ k => (m k).1) (fun _ => ⟨one, one⟩) fun _ => i
  have e₂ := (𝒜.len_of (f := row fun _ : Unit => π) (s := fun _ => s ()) (y := fun _ => x) wt (fun _ _ => ⟨f, On.mono o (by sites)⟩)
    fun _ => ⟨by sites, k.mem, (hs ()).1 ▸ k.len.trans_eq (Root.len_move ..)⟩).trans_le ((R n).length.submatrix_le (row (π * x ·)) (fun q : Σ _ : Unit, κ => q.2))
  rw [w', vol_eq fun j => (M.width_pos j).le] at le
  rw [Root.len, show (mat (row fun _ : Unit => π)).ker = π.ker from ker_mat_unit _, M.size_eq (ker_mem (On.mono o (by sites)))] at eq
  simp at e₁ eq; linarith! [show 𝒜.len (fun _ => E) (row (v * h ·)) = _ from e₁, e₂.trans eq.ge]

end Forms
end SteinbergForms.Twigs.Stage.Roots
