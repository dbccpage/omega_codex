import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.RationalLineCounts
import Gln.GaussianModel.SteinbergForms.Sheets.Splitting.Hensel
import Gln.GaussianModel.SteinbergForms.Sheets.ValuedExtensions

noncomputable section

namespace SteinbergForms.Local
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Theta Sheets Lengths
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Roots)

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {I J α β : Type} {θ s : ℝ}

theorem exists_extend [Finite J] (E : WeakValuedExtension K) {u : J → Bop K} (n : ∀ j, ‖u j‖ ≤ 1) : ∃ v : J → Bop E.Ω, (∀ j, ‖v j‖ ≤ 1) ∧ (∀ j, (v j).val = E.emb.onMap (u j).val) ∧
    ∀ Y, ∀ θ, opLength v (E.emb <| Y ·) θ = opLength u Y θ := by
  have h : IsScalingEmbedding E.emb 1 := ⟨one_pos, by intros; simp [E.test_eq, *]⟩
  have b (j) : (E.emb.onMap (u j).val).act (ball 0) ≤ ball 0 := by simpa [-IsScalingEmbedding.mod_le_iff, Split.mod_act, Bop.lattice] using h.mod_le_iff.2 (Bop.norm_le_one_iff.1 (n j))
  refine ⟨fun j => .mk _ ⟨0, b j⟩, fun j => Bop.norm_le_one_iff.2 (b j), fun _ => rfl, fun Y θ => ?_⟩
  refine .trans ?_ ((h.len_mod _ _ (within_opSol n Y θ (M := ball 0))).trans (div_one _))
  rw [opLength, h.mod_ball_zero, opSol, opSol, Hom.map_inter]
  congr! with j
  simp only [Lin.Map.submodulePreimage, Lin.Map.preimage, ← Hom.map_graph, Bop.val_mk]; simp
  simp only [← Hom.map_graph, h.mod_sub]

variable [AdicField σ K] {𝒱 : Ultrafilter I} (V : ValuedPow 𝒱 1 K)

section
variable {κ : I → σ → Type} {ρ : I → J → σ → Type} [∀ m i, Fintype (κ m i)] (a : ∀ m j i, Matrix (ρ m j i) (κ m i) Cl) {C : Config V.K J}

def IsKernel (C : Config V.K J) : Prop := ∃ R : ∀ m, Chart (κ m), (∀ m, Lengths.Full K (R m)) ∧ (∀ m, ↑(R m).sites ⊆ C.sites) ∧
  ∀ j, C.ker j = (V.lim fun m => (ops K (R m) (a m) j).val.graph).comap .inl

theorem exists_isKernel [∀ m, HasChart (κ m)] : ∃ C, IsKernel V a C := by
  obtain ⟨u, i, -⟩ := exists_apart Unit
  choose R f l using fun m => Lengths.exists_full K (κ m) (i ())
  exact ⟨limIn V a l, R, f, l, fun _ => rfl⟩

variable {V a}

theorem IsKernel.isLimit [∀ m, HasChart (κ m)] (h : IsKernel V a C) : IsLimit V a C := let ⟨_, f, l, e⟩ := h; isLimit_of (fun m => realises_ops (f m) (l m)) e

theorem IsKernel.comap (h : IsKernel V a C) (p : α → J) : IsKernel V (fun m x => a m (p x)) (C.comap p) := h.imp fun _ ⟨f, l, e⟩ => ⟨f, l, fun _ => e _⟩

theorem IsKernel.move [∀ m, HasChart (κ m)] (h : IsKernel V a C) (g) : IsKernel V a (C.move g) := by
  obtain ⟨R, f, l, e⟩ := h
  refine ⟨(R · |>.move g), fun m => (f m).move (by simp), fun m => Finset.coe_image.trans_subset (image_mono (l m)), fun j => ?_⟩
  have : HasLim (K := fun _ => K) fun m => (ops K (R m) (a m) j).val.graph := .of_on C.countable fun m => (on_ordOp ..).mono (l m)
  simp only [Config.move_ker, e, ops, ← perm_ordOp, Bop.val_perm, ← Hom.map_graph, V.lim_perm, Hom.map_comap]

theorem count_map_le [Fintype α] {u : I → J → Bop K} (h : ∀ m, Realises C.sites (u m) (a m)) (e : ∀ j, C.ker j = (V.lim fun m => (u m j).val.graph).comap .inl) (p : α → J)
    {Y : α → K.Sub Unit} (q : 0 < θ) (l : ∀ᶠ m in 𝒱, 1 - s ≤ test (fun x => a m (p x)) Y θ) (E : WeakValuedExtension V.K) (Y') :
    ((C.comap p).map E.emb).count Y' ≤ s + ∑ x, distMod θ (Y' x) (E.emb (V.diag one_pos (Y x))) := by
  have (j : J) : HasLim (K := fun _ => K) fun m => (u m j).val.graph := .of_on C.countable fun m => (h m).lies j
  choose t n x using fun j => exists_lim_graph V fun m => Bop.norm_le_one_iff.1 ((h m).norm j)
  obtain ⟨⟨S, c, o⟩, S', c', o'⟩ := And.intro (GaussianFoundations.exists_on_family Y) (GaussianFoundations.exists_on_family Y')
  obtain ⟨g, d⟩ := C.exists_disjoint (c.union c')
  rw [disjoint_union_right] at d
  let v (x : α) : Bop V.K := g • .mk _ ⟨0, n (p x)⟩
  have k (x) : ‖v x‖ ≤ 1 := (Bop.norm_perm ..).trans_le (Bop.norm_le_one_iff.2 (n _))
  simp only [test, (h _).length p fun x => On.mono (o x) d.1.subset_compl_left] at l
  replace l := ge_of_tendsto ((tendsto_opLength_lim (V := V) (C.countable.image g) (fun m x => ((h m).lies (p x)).perm g) (by simpa using fun m x => (h m).norm (p x)) k
    (fun j => by simp only [v, Bop.val_perm, Bop.val_mk, ← Hom.map_graph, x, V.lim_perm]) (fun _ => Y) q).div_const θ) l
  obtain ⟨w, nw, val, len⟩ := exists_extend E k
  have ker (j) : C.ker j = (t j).ker := by rw [e, ← x]; ext; simp [Lin.Map.mem_graph, eq_comm, Pi.zero_def]
  have sol : (((C.comap p).map E.emb).move g).sol Y' = Lin.Sub.inter fun x => (w x).val.ker ⊔ Y' x := by rw [← Config.map_move]; simp [Config.sol, ker, val, v]
  have on (j) : (w j).On (g '' C.sites) := by
    rw [Bop.On, val, ← Hom.map_graph]
    exact E.emb.on (Bop.On.perm (a := .mk _ ⟨0, n (p j)⟩) (show On C.sites (t _).graph from x _ ▸ V.on_lim (.of_forall fun m => (h m).lies _)) g)
  have off : (((C.comap p).map E.emb).move g).Off Y' := fun x => On.mono (o' x) d.2.subset_compl_left
  rw [Config.count_eq_move off, sol]
  simp only [← V.diag_apply one_pos, ← len] at l
  linarith [ge_of_tendsto (tendsto_opLength nw on off) ((eventually_ge_atTop θ).mono fun _ => opLength_div_mono nw q),
    Zeros.opLength_le_add nw (fun x => E.emb (V.diag one_pos (Y x))) Y' q,
    Finset.sum_le_sum (s := .univ) fun x _ => excMod_le_distMod (Y' x) (E.emb (V.diag one_pos (Y x))) q.le]

end

theorem count_tensor_le [Fintype α] [Fintype β] [DecidableEq β] {V} {κ : I → β → σ → Type} {ρ : I → β → J → σ → Type} [∀ m b i, Fintype (κ m b i)] [∀ m b, HasChart (κ m b)]
    {a : ∀ m b j i, Matrix (ρ m b j i) (κ m b i) Cl} {C : β → _} (h : ∀ b, IsKernel (𝒱 := 𝒱) V (a · b) (C b)) (k : ∀ m b j, IsInt (a m b j)) (p : α → β × J)
    {Y : α → K.Sub Unit} (q : 0 < θ) (l : ∀ᶠ m in 𝒱, 1 - s ≤ test (fun x => tensor (a m) (p x)) Y θ) (E : WeakValuedExtension V.K) (Y') :
    (((Config.tensor C).comap p).map E.emb).count Y' ≤ s + ∑ x, distMod θ (Y' x) (E.emb (V.diag one_pos (Y x))) := by
  obtain ⟨g, d, e⟩ := Config.exists_tensor C
  choose R f o ker using fun b => (h b).move (g b)
  exact e ▸ count_map_le (C := .join _) (fun m => realises_tensor (k m) (f · m) (o · m) d) (fun j => ker j.1 j.2) p q l E Y'

namespace Sections
variable {n : ℕ} [NeZero n] {H Δ A ι : Type} [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]} (𝒮 : Sections σ A toH mat)
  {𝒦 : Ultrafilter ℕ} (o : Fin n) (B b : GL (Fin n) ℚ_[ℓ]) (r : ℝ) (g : H)

def IsSection (x : ∀ ⦃P : Power K 𝒦⦄, Fibre P → Family P.V.K A) : Prop := ∀ w, ∃ (C : ℝ) (M : ℕ → 𝒮.Reader (A × ℝ) (Roots Cl) g w), ∀ ⦃P : Power K 𝒦⦄ (F : Fibre P),
  (∀ m, (M m.1).Good (F.pt m) id (levels o B b r m.1 (F.pt m)) C m.1) ∧ IsKernel P.V (fun m => (M m.1).mat (F.pt m)) (x F w)

variable {r} in
variable (K 𝒦) in
theorem exists_isSection (p : 0 < r) : ∃ x, 𝒮.IsSection (K := K) (𝒦 := 𝒦) o B b r g x := by
  obtain ⟨⟨_, -, L⟩, R, -, wide, c, ρ⟩ := And.intro (levels_spec o B b p) exists_wide
  obtain ⟨C, h⟩ := (𝒮.exists_onLine L ρ).exists
  choose M h using h g
  choose x k using fun (P : Power K 𝒦) (F : Fibre P) w => exists_isKernel P.V fun m => (M w m.1 m.1).mat (F.pt m)
  exact ⟨x, fun w => ⟨C, fun k => M w k k, fun P F => ⟨fun m => (h w).good _ _ _ (wide _ (F.small m)), k P F w⟩⟩⟩

variable {𝒮 o B b r g}

theorem IsSection.converges {x} (h : 𝒮.IsSection o B b r g x) {P : Power K 𝒦} (F : Fibre P) : 𝒮.Converges P.V (fun _ => g) (fun m => levels o B b r m.1 (F.pt m)) (x F) :=
  fun w => (h w).imp fun _ ⟨M, h⟩ => ⟨fun m => ⟨_, _, fun _ => (M m.1).mat (F.pt m)⟩, fun m j => (((h F).1 m).reads j).int, fun D =>
    (P.tendsto_fst.eventually (P.free (tendsto_natCast_atTop_atTop.eventually_ge_atTop D))).mono fun m o =>
      have k := ((h F).1 m).mono le_rfl o; ⟨k.1, k.2, k.3, k.4⟩, (h F).2.isLimit⟩

theorem near_graph [Finite ι] {k : Lin} (T : Test k ι A) {b r g x : ι → _} (h : ∀ l, 𝒮.IsSection o B (b l) (r l) (g l) (x l)) (big : ∀ l, 1 ≤ r l / ‖(B * b l).1.det‖)
    {Y : Fin T.m → K.Sub Unit} (l : 1 - 𝒮.farRank T Y g (B * b ·) (fun l => r l / ‖(B * b l).1.det‖) (B.1 · o) < s) : ∃ θ > 0, ∀ᶠ M in atTop, ∀ (P : Power K 𝒦) (F : Fibre P),
      F.OnCircle M → ∀ (E : WeakValuedExtension P.V.K) Y', ((T.config (x · F)).map E.emb).count Y' ≤ s + ∑ a, distMod θ (Y' a) (E.emb (P.diag (Y a))) := by
  choose E adapted L using fun l => levels_spec o B (b l) (pos_of_mul_pos_left (one_pos.trans_le (big l)) (inv_nonneg.2 (norm_nonneg _)))
  choose C M h using fun j => h (T.label j) (T.degree j)
  obtain ⟨G, f⟩ := 𝒮.exists_atGraphs T g o E fun l => (L l).pos
  have far : (G 1).IsFar (B * b ·) _ (B.1 · o) := ⟨big, o, (E · 1), fun l => by simpa [show stretch o 1 = 1 from stretch_pow o 0] using adapted l 1,
    by simpa only [norm_one, div_one] using f 1 one_ne_zero⟩
  obtain ⟨t, l, ts⟩ := exists_between l
  have p := half_pos (sub_pos.2 ts)
  obtain ⟨e, pe, le⟩ := far.exists_count_le (column_ne o B) Y l
  have pη := lt_min pe one_pos
  obtain ⟨C', nr, f, lC⟩ := ((eventually_all.2 fun l => (L l).near 1 norm_one.le (by rw [norm_one, div_one]; exact big l)).and
    ((f 1 one_ne_zero).and (eventually_all.2 fun j => eventually_ge_atTop (C j)))).exists
  obtain ⟨V, m, N⟩ := 𝒮.compare K T p
  obtain ⟨θ, N, q, deep⟩ := ((N C').and ((eventually_gt_atTop 0).and ((tendsto_test ((G 1).mats () (min e 1)) Y).eventually_const_lt (sub_lt_self _ p)))).exists
  obtain ⟨δ, nr, pδ⟩ := ((eventually_all.2 fun l => nr l (4 * θ / (min e 1 - 0))).and self_mem_nhdsWithin).exists
  refine ⟨θ, q, ?_⟩
  filter_upwards [((tendsto_rpow_atBot_of_base_gt_one _ Bop.one_lt).comp
    (tendsto_neg_atTop_atBot.comp (tendsto_rpow_atTop_of_base_gt_one _ Bop.one_lt))).eventually_le_const pδ] with R tiny P F circle
  rw [← lower_zero (x · F)]
  refine count_tensor_le (fun j => (h j F).2.comap fun a => (T.site a, T.order a - 0)) (fun m j _ => (((h j F).1 m).reads _).int) (fun a => (T.factor a, a)) q ?_
  filter_upwards [P.tendsto_fst.eventually (P.free ((eventually_all.2 nr).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * θ / (min e 1 - 0)))))] with i ⟨nr, D⟩
  have := N (by simp) pη (min_le_right ..) le_rfl (M := (M · i.1)) (U := fun l => levels o B (b l) (r l) i.1 (F.pt i)) (fun j => ((h j F).1 i).mono (lC j) D) (f _)
    (fun l => (nr l _ (by rw [one_smul]; exact (circle.near i).trans tiny)).covers m) Y
  exact le_of_add_le_add_right (this.trans' (deep.le.trans' (by linarith [le _ ⟨by linarith, min_le_left e 1⟩])))

end Sections
end SteinbergForms.Local
