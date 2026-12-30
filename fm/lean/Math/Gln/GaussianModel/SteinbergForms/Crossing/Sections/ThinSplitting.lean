import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.BundleSplitting
import Gln.GaussianModel.SteinbergForms.Cycles.Ultrapowers
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Twigs
open GaussianFoundations.Laurent (Op unit_fun_eq)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι : Type} [MulAction G P] [Fintype ι] [DecidableEq ι] {S : Variety Ω G P} {F : S.Ground}
  {U Z : Set Site} {w ε : ℝ} {lo hi : ι → Cell G}

abbrev kernels (M : Tuple Ω G P ι) (x : ι → P) (β : ι → Cell G) : Ω.Sub Unit := Finset.univ.sup fun j => (M.frame j).K (x j) (β j)

omit [DecidableEq ι] in
theorem on_kernels (M : Tuple Ω G P ι) (x β) : On M.sites (kernels M x β) := Class.finsetSup _ fun j _ => On.mono (Frame.on_K ..) (Set.subset_iUnion (M.frame · |>.sites) j)

theorem split_at {Y : Sheaf Ω G P ι} (b : Y.IsBundle F w) (u : U.Countable) (y : Y.LiesOn U) (z : Z.Infinite) (d : Disjoint U Z) (x : ι → P)
    (i : ∀ j, (Y.cell j).Inside (hi j)) : ∀ᶠ β in thins G ι, ∀ ε > 0, ∃ (M : Tuple Ω G P ι) (p : Option ι → Op Ω),
      (∀ j, S.Fits (M.frame j) (Y.cell j)) ∧ M.Within F w ∧ M.sites ⊆ Z ∧ ∀ o, F.const (p o).graph ∧
        (p o).range ≤ Y.space ⊓ M.space ⊓ (o.elim Y.rel fun j => (M.frame j).D (Y.frame j) (Y.cell j)) ∧
        exc ((asMap (1 - ∑ o, p o)).image (M.space ⊓ (Y.space ⊓ part Y x hi o))) (kernels M x β) ≤ ε * M.unit := by
  classical
  have fit (j) : ∀ᶠ β in G.thin, ∀ M : Tuple Ω G P ι, M.Within F w → S.Fits (M.frame j) β :=
    have ⟨_, m, e⟩ := S.exists_frame (Width.pos_const.2 (inv_pos.2 (((Y.frame j).width_pos 0).trans_le (b.within.width j 0).2)))
    (S.thin_fits m).mono fun _ f _ h => f.of_width_le (F.subset (h.mem j)) (e ▸ (h.width j · |>.1))
  filter_upwards [eventually_pi fun j => (fit j).and (i j).margin_right] with β h ε pos
  have := Y.unit_pos
  obtain ⟨s, sz⟩ : ∃ s : Y.Splitting F w (ε / (2 * (2 * Y.unit + 1))) (.image β .univ), s.M'.sites ⊆ Z := by
    obtain ⟨s⟩ := b.split (ε / (2 * (2 * Y.unit + 1))) (by positivity) (.image β .univ)
    obtain ⟨g, e, l⟩ := exists_perm_into (R := Z) (u.mono (Set.inter_subset_left (t := s.M'.sitesᶜ))) s.M'.countable (z.mono (by sites))
    rw [← (y.inter s.off').move_eq e]
    refine ⟨s.move g, (s.M'.move_sites g).trans_subset (Set.image_subset_iff.2 fun a m => (l ⟨a, m, rfl⟩).resolve_left fun k => k.2 ?_)⟩
    rwa [g.injective (e _ k)]
  replace y := y.inter s.apart
  replace u := u.mono (Set.inter_subset_left (t := s.sitesᶜ))
  obtain ⟨sub, oc, oc', oφ⟩ := s.lies
  obtain ⟨m, a, c, le, hm, one⟩ := exists_sum_one F.rich (u.union s.M'.countable) s.const.2.1 (by sites) s.pos
  obtain ⟨τ', mτ, lift⟩ := exists_choice_off (Θ := s.φ.graph ⊓ (s.C ⊓ s.M.space).comap .fst) F.rich u
    (Class.inf _ s.const.2.2.1 (Class.comap _ (Class.inf _ s.const.1 (s.M.const_space s.within.1.mem)))) (by sites [s.M.on_space])
  obtain ⟨τ, rfl, hτ⟩ := exists_mat mτ
  obtain ⟨p, ep, cp⟩ := exists_mat s.const.2.2.2
  have cs := F.const.inf (Y.const_space b.within.mem) (s.M'.const_space s.within.2.mem)
  obtain ⟨_, cz, k⟩ := F.rich.exists_isCompl (le_baseConstantPart cs)
  obtain ⟨π, eπ, cπ⟩ := exists_mat (hasMap_projAlong k cs cz)
  replace eπ (z) : (fun _ => π () () z) = projAlong k fun _ => z := by simp [← eπ]
  replace ep (z) : (fun _ => p () () z) = s.p fun _ => z := by simp [← ep]
  have up {A} (o : On (U ∩ s.sitesᶜ) A) {z} (n : (fun _ => z) ∈ s.M'.space ⊓ A) (r) :
      (fun _ => τ () () (c r z)) ∈ s.C ⊓ s.M.space ⊓ A ∧ s.φ (fun _ => τ () () (c r z)) = fun _ => c r z := by
    have := lift (fun _ => c r z) (mem_map_snd.2 ((mem_image.1 (s.onto.ge
      ⟨(hm r).2.2 (by simp), apply_mem (On.indep_compl (On.inr s.M'.on_space) (hm r).2.1.2) n.1⟩)).imp (by simp +contextual)))
    simp only [rel_inf, Lin.Map.rel_graph, rel_comap_fst, mat_apply, Fintype.sum_unique] at this
    exact ⟨⟨this.2, apply_mem (On.indep_compl o (hτ ..).2) (apply_mem (On.indep_compl (On.inl o) (hm r).2.1.2) n.2)⟩, this.1⟩
  obtain ⟨q, hq, sum⟩ := exists_sum_op (B := fun o : Option ι => Y.space ⊓ s.M'.space ⊓ o.elim Y.rel fun j => (s.M'.frame j).D (Y.frame j) (Y.cell j))
    (q := ∑ r, a r * p () () * τ () () * c r * π () ()) F.rich
    (fun o => Class.inf _ cs (o.rec b.const fun j => F.const_D (s.within.2.mem j) (b.within.mem j) (s.off'.disjoint j j) (s.fits j).2 (b.fits j)))
    (op_sum fun r => op_mul (op_mul (op_mul (op_mul (hm r).1.1 (cp ..)) (hτ ..).1) (hm r).2.1.1) (cπ ..)) fun t n => by
      obtain ⟨z, e⟩ := Op.mem_range.1 n
      have i := eπ z ▸ projAlong_mem k fun _ => z
      rw [iSup_option, ← Finset.sup_univ_eq_iSup, show t = ∑ r, fun _ => a r (p () () (τ () () (c r (π () () z)))) by simp [unit_fun_eq, ← e]]
      exact (Y.null_id s.M').le (sum_mem fun r _ => apply_mem (On.indep_compl (y.null ..) (hm r).1.2) (s.into (mem_image.2 ⟨_, (up y.space ⟨i.2, i.1⟩ r).1, (ep _).symm⟩)).2)
  refine ⟨s.M', q, (s.fits · |>.2), s.within.2, sz, fun o => ⟨(hq o).1, (hq o).2, ?_⟩⟩
  refine (quotRank_image_sum_le (a := a) (B := (s.φ - s.p).image (s.C ⊓ s.M.space ⊓ (Y.space ⊓ part Y x hi o))) (K := kernels s.M' x β) (fun z n => ?_) fun r => ?_).trans
    ((mul_le_mul_of_nonneg_left (splitting_le s (by positivity) _ o fun j => ⟨by simp, (h j).1 _ s.within.1, (h j).1 _ s.within.2, b.fits j, (h j).2⟩)
      (Nat.cast_nonneg _)).trans ?_)
  · have t := up (z := z ()) (A := Y.space ⊓ part Y _ hi o) (Class.inf _ y.space (o.rec y.rel fun j => On.mono (Frame.on_K ..) (y.frame j))) n
    refine ⟨_, fun r => mem_image.2 ⟨_, (t r).1, rfl⟩, ?_⟩
    rw [sum]; simp [(t _).2, ← ep, one, show π () () (z ()) = z () from congrFun ((eπ _).trans ((projAlong_eq_self k).2 ⟨n.2.1, n.1⟩)) ()]
  · simpa only [Twigs.pow_unit] using image_pow_le (f := asMap (a r)) (On.indep_compl (On.inr (on_kernels s.M' x β)) (hasMap_mat fun _ _ => (hm r).1.2)).symm
  have := s.M'.unit_pos
  rw [Fintype.card_fin]; field_simp; linarith

omit [Fintype ι] [DecidableEq ι]

theorem exists_idem {k : SubField Ω} {A : Ω.Sub Unit} (r : k.Rich) (h : k A) : ∃ π : Op Ω, k π.graph ∧ π * π = π ∧ π.range = A := by
  obtain ⟨_, c, i⟩ := r.exists_isCompl (le_baseConstantPart h)
  obtain ⟨π, e, m⟩ := exists_mat (hasMap_projAlong i h c)
  replace e (z) : (fun _ => π () () z) = projAlong i fun _ => z := by simp [← e]
  have mem (z) := e z ▸ projAlong_mem i fun _ => z
  have fix {z} (h : (fun _ => z) ∈ A) : π () () z = z := congrFun ((e z).trans ((projAlong_eq_self i).2 h)) ()
  exact ⟨π () (), m .., DFunLike.ext _ _ fun z => fix (mem z), le_antisymm (fun z n => (Op.mem_range.1 n).elim fun t e => by simpa only [e] using mem t)
    fun z n => Op.mem_range.2 ⟨_, fix n⟩⟩

omit [Tensor Ω] [Complete Ω] in
theorem idem_mul {π x : Op Ω} (e : π * π = π) (le : x.range ≤ π.range) : π * x = x := DFunLike.ext _ _ fun z =>
  (Op.mem_range.1 (le (x := fun _ => x z) (by simp))).elim fun t h => by simpa [h] using congr($e t)

theorem image_limOp [IsRich Ω] {𝒰 : Ultrafilter ℕ} (x : ℕ → Op Ω) (A : ℕ → Ω.Sub Unit) : (asMap (limOp 𝒰 x)).image (ulim 𝒰 A) = ulim 𝒰 fun i => (asMap (x i)).image (A i) := by
  choose π _ _ e using fun i => exists_idem (k := ⊤) (A := A i) IsRich.out trivial
  have h {K : Lin} [Tensor K] (f g : Op K) : (asMap f).image g.range = (f * g).range := by
    ext z; simp only [mem_image, Op.mem_range, unit_fun_eq, mat_apply]
    exact ⟨fun ⟨x, ⟨a, e⟩, h⟩ => ⟨a, by simpa [e] using h⟩, fun ⟨a, e⟩ => ⟨fun _ => g a, ⟨a, rfl⟩, by simpa using e⟩⟩
  obtain rfl := funext e
  rw [← range_limOp, h, ← map_mul, range_limOp]; simp only [h, Pi.mul_apply]

abbrev sheaf (T : Frame Ω G P) (ψ : Cell G) (rel : Ω.Sub Unit) : Sheaf Ω G P Unit := ⟨⟨fun _ => T, Subsingleton.pairwise⟩, fun _ => ψ, rel⟩

variable (F w U) in
structure Late (l : Filter ℕ) (T : Frame Ω G P) (ψ : Cell G) (rel : ℕ → Ω.Sub Unit) : Prop where
  within : (sheaf T ψ ⊥).Within F w
  const (i) : F.const (rel i)
  split {U Z : Set Site} {hi : Unit → Cell G} (x) : U.Countable → (∀ i, (sheaf T ψ (rel i)).LiesOn U) → Z.Infinite → Disjoint U Z → (∀ j, ψ.Inside (hi j)) →
    ∀ᶠ β in thins G Unit, ∀ ε > 0, ∀ᶠ i in l, ∃ (M : Tuple Ω G P Unit) (p : Option Unit → Op Ω), letI Y := sheaf T ψ (rel i)
      M.Within F w ∧ M.sites ⊆ Z ∧ ∀ o, F.const (p o).graph ∧ (p o).range ≤ Y.space ⊓ M.space ⊓ (o.elim Y.rel fun j => (M.frame j).D T ψ) ∧
        exc ((asMap (1 - ∑ o, p o)).image (M.space ⊓ (Y.space ⊓ part Y x hi o))) (kernels M x β) ≤ ε * M.unit

theorem Late.of_isBundle [IsRich Ω] {𝒰 : Ultrafilter ℕ} (W : F.Power 𝒰) {T ψ rel} (mem : T ∈ F.frames) (const : ∀ i, F.const (rel i))
    (b : (sheaf (W.ext.frame T) ψ (ulim 𝒰 rel)).IsBundle W.ground w) : Late F w 𝒰 T ψ rel := by
  have t := F.subset mem
  refine ⟨⟨fun _ => mem, fun _ => W.ext.width_eq t ▸ b.within.width ()⟩, const, fun {U Z hi} x u y z d i => ?_⟩
  filter_upwards [split_at b u ⟨fun _ => (W.ext.sites_eq t).trans_subset ((y 0).frame ()), on_ultralimit (.of_forall (y · |>.rel))⟩ z d (fun j _ => x j) i] with β h ε pos
  obtain ⟨⟨M', _⟩, p', fits, within, sub, h⟩ := h _ (half_pos pos)
  obtain ⟨M, m, e⟩ := within.mem ()
  obtain rfl : (fun _ => W.ext.frame M) = M' := funext fun _ => e
  have s := F.subset m
  replace sub : M.sites ⊆ Z := by simpa [Tuple.sites, W.ext.sites_eq s] using sub
  have off : Disjoint M.sites T.sites := d.symm.mono sub ((y 0).frame ())
  let B (i) (o : Option Unit) := T.space ⊓ M.space ⊓ o.elim (rel i) fun _ => M.D T ψ
  choose π cπ idem range using fun o i => exists_idem (A := B i o) F.rich (Class.inf _ (Class.inf _ (F.const_space mem) (F.const_space m))
    (o.rec (const i) fun _ => F.const_D m mem off ((W.ext.fits_iff s).1 (fits ())) ((W.ext.fits_iff t).1 (b.fits ()))))
  choose p lim cp using fun o => exists_limOp (fun _ => F.rich) (h o).1 Set.countable_empty (by simp)
  have space {N} (n : N ∈ S.frames) : (W.ext.frame N).space = ulim 𝒰 fun _ => N.space := by rw [W.ext.space_eq n, W.emb_eq]; rfl
  have eq (o) : limOp 𝒰 (π o * p o) = p' o := by
    rw [map_mul, lim]
    refine idem_mul (by rw [← map_mul]; exact congrArg _ (funext (idem o))) ((h o).2.1.trans_eq ?_)
    simp only [range_limOp, range, B, ultralimit_inf, Tuple.space, Finset.univ_unique, Finset.inf_singleton, space t, space s, W.ext.D_eq s t off, W.emb_eq]
    cases o <;> rfl
  have small (o) := (tendsto_exc_ultralimit 𝒰 (fun i => (asMap ((1 - ∑ o, π o * p o) i)).image (M.space ⊓ (T.space ⊓ part (sheaf T ψ (rel i)) x hi o)))
    fun _ => M.K (x ()) (β ())).eventually_le_const (u := ε * M.unit) <| lt_of_le_of_lt (le_of_eq_of_le (by
      simp only [← image_limOp, map_sub, _root_.map_one, map_sum, eq, ultralimit_inf, Tuple.space, kernels, Finset.univ_unique, Finset.inf_singleton, Finset.sup_singleton, space t, space s, W.K_eq]
      cases o <;> simp only [part, Option.elim, W.K_eq]) (h o).2.2) (by simpa [Tuple.unit, W.ext.unit_eq s, M.unit_pos])
  filter_upwards [eventually_all.2 small] with i small
  refine ⟨(sheaf M ψ ⊥).toTuple, fun o => π o i * p o i, ⟨fun _ => m, fun _ => W.ext.width_eq s ▸ within.width ()⟩, by simpa [Tuple.sites], fun o => ?_⟩
  simp only [Tuple.space, Tuple.unit, kernels, Finset.univ_unique, Finset.inf_singleton, Finset.sup_singleton, Finset.prod_singleton]
  exact ⟨op_mul (cπ o i) (cp o i).1, Op.range_mul_le.trans (range o i).le, by simpa only [Pi.sub_apply, Finset.sum_apply] using! small o⟩

end SteinbergForms.Sections
