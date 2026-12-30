import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Dense.Limit
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Powers

namespace SteinbergRankThree.Descent

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Maass Hodge Filter Copy

theorem FlatCopy.rises_pair {K F : Lin} [Tensor K] [Tensor F] [Complete F] {e : SitedFieldEmbedding K F} {S P} {C : ℕ → F.Sub Unit} {n} (φ : FlatCopy e S P C n)
    (i j) (β : Type) [Finite β] (Z) (o : On Sᶜ Z) :
    rk (((C i).prod (C j)).right β ⊓ Z) ≤ rk (((φ.left (φ.copy i)).prod (φ.left (φ.copy j))).right β ⊓ φ.right Z) := by
  let e : β × (Unit ⊕ Unit) ≃ (Unit × β × (Unit ⊕ Unit)) × Unit := ⟨fun p => (((), p), ()), (·.1.2), fun _ => rfl, fun _ => rfl⟩
  have key {L : Lin} [Tensor L] (X : ℕ → L.Sub Unit) (Z) : rk (((X i).prod (X j)).right β ⊓ Z) =
      rk ((Lin.Sub.pi fun p : Unit × β × (Unit ⊕ Unit) => perm 1 (X (p.2.2.elim (fun _ => i) fun _ => j))) ⊓ Z.reindex e) := by
    rw [← rk_reindex (e := e)]
    congr 1; ext; simp [e, Unique.forall_iff]
  rw [key C, key fun n => φ.left (φ.copy n)]
  simpa using φ.rises (fun _ : Unit => 1) (fun p : β × (Unit ⊕ Unit) => p.2.elim (fun _ => i) fun _ => j) (Z := Z.reindex e) Subsingleton.pairwise
    (by simpa [Set.iInter_const] using Class.reindex _ (e := e) o)

theorem Copy.Probe.dist_inf_le {Ω : Lin} [Tensor Ω] {k : SubField Ω} {P R η O K Y C g} (p : Probe k P η O K) (c : k C) (s : Sections η O K Y C)
    (y : On Rᶜ Y) (l : P ⊆ R) (o : On R g) (i : IsCompl K g) : dist (g ⊓ (C ⊔ K)) (g ⊓ Y) ≤ 4 * η * rk g := by
  have r : exc g K = rk g := by simp [excess_eq_rank_sub_rank_inf₂, i.symm.inf_eq_bot]
  have a : exc g (K ⊔ Y) = rk g * exc ⊤ Y := by simpa [r] using congr(($(Maass.sys_mul o (On.mono p.on_K l) (Class.top _) y)).rank).symm
  have b : exc g Y = rk g * exc ⊤ Y := by simpa using congr(($(Maass.sys_mul o (Class.bot _) (Class.top _) y)).rank).symm
  have e : g ⊓ Y = g ⊓ (Y ⊔ K) := dist_eq_zero.1 <| by
    rw [dist_of_le (inf_le_inf_left _ le_sup_left), sup_comm]; linarith [excess_eq_rank_sub_rank_inf₂ g Y, excess_eq_rank_sub_rank_inf₂ g (K ⊔ Y)]
  have t : exc ⊤ K = rk g := by rw [← r, exc, exc, i.symm.sup_eq_top, top_sup_eq]
  grw [e, ← t, ← p.dist_le c s (On.mono y (Set.compl_subset_compl.2 l)), dist_eq_excess_add_excess, dist_eq_excess_add_excess, excess_inf_inf, excess_inf_inf]
  simp

theorem Copy.Sections.map {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {F : SubField Ω} {η O K Y C} (s : Sections η O K Y C) (σ : PartialFieldEmb F Ω') (o : F O) (k : F K)
    (y : F Y) (c : F C) : Sections η (σ O) (σ K) (σ Y) (σ C) :=
  ⟨by simpa [exc, o, y, c] using s.many, by rw [← σ.map_sup y k, σ.exc_apply_apply c (F.sup y k), ← σ.map_top, σ.exc_apply_apply F.top k]; exact s.near⟩

variable {G : HaarGroup} {A : Base G} {S : Set Site} {δ : ℝ}

theorem Copy.Probes.exists_copy {B₀ B : A.Over} (f : B₀.Hom B) (flat : FlatExt B₀.base) {Y P C n} (σ : Probes B Y S P C)
    (φ : FlatCopy f.emb S (⋃ n, P n) C n) (oc : ∀ n, On (S ∪ P n) (φ.copy n)) (small : 5 * 2⁻¹ ^ n ≤ δ * exc ⊤ Y) :
    ∃ (N E : A.Over) (l : N.Hom E) (r : B.Hom E) (X' : Sys N.Ω), FlatExt N.base ∧ X'.Over N.v.const N.v.field ∧
      (∀ Λ ≥ 0, (sys ⊤ Y).hull B.v.const Λ ≤ X'.hull N.v.const Λ + δ * Λ) ∧ ∀ (m : ℕ) (M : Sys B.Ω), M.Over B.v.const B.v.field →
        ∀ Λ ≥ 0, (l.sys X' ^ m * r.sys M).hull E.v.const Λ ≤ (sys ⊤ Y ^ m * M).hull B.v.const Λ := by
  let N := B₀.map φ.base
  let r := B.toMap φ.right
  let l : N.Hom (B.map φ.right) := ⟨φ.left, (congrArg (·.comp B₀.base) φ.comm).trans (congrArg φ.right.comp f.comm)⟩
  have same {K : A.Ω.Sub Unit} (k : A.v.field K) : l.fn.emb (N.incl.fn.emb K) = r.fn.emb (B.incl.fn.emb K) := by
    rw [← N.incl.fn_comp l k, ← B.incl.fn_comp r k, show l.comp N.incl = r.comp B.incl from Base.Over.Hom.ext l.comm]
  have sub := Set.subset_iUnion P
  have dj := Set.disjoint_iUnion_left.2 σ.disjoint
  have c (E : A.Over) (X : E.k.Sub Unit) := E.const_eq.ge (E.const.range_self X)
  obtain ⟨Y', y, o, e, h⟩ := σ.exists_limit (N := N) oc φ.rk_eq fun i j K k o => by
    have sum {L : Lin} (X Y : L.Sub Unit) : (X.prod Y).map (.fst + .snd) = X ⊔ Y := (Lin.Sub.sup_eq_map ..).symm
    have := ((Base.Over.Hom.Falls.of_inf (r := r) (by simp [φ.rk_eq]) (φ.rises_pair i j)).map (.fst + .snd)).rk_le (B.incl.fn.field k)
      (B.incl.fn.emb.on k o)
    rw [← l.fn.emb.rk_eq (Class.sup _ (N.v.const_le (c N _)) (N.incl.fn.field k)), l.fn.emb.map_sup (N.v.const_le (c N _)) (N.incl.fn.field k),
      same k, l.fn_const]
    rwa [sum, sum, ← φ.left.map_sup] at this
  refine ⟨N, _, l, r, sys ⊤ Y', flat.trans φ.flat, Sys.over_sys.2 ⟨Class.top _, y, e ▸ σ.pos⟩, fun Λ q => ?_, fun m M x Λ q => ?_⟩
  · obtain rfl | q := q.eq_or_lt
    · simp
    obtain ⟨O, K, k, p, le, s, s'⟩ := h n
    have p' (E : A.Over) := E.const_eq ▸ Probe.map (B := A.self) p k E.incl
    have a := (p' N).le_surplus s' (On.compl o dj) (sub n) q
    have b := (p' B).surplus_le s (On.compl σ.on dj) (sub n) q le
    rw [excess_top_fn_emb _ N.incl (A.v.const_le p.const), ← N.const_eq] at a
    rw [excess_top_fn_emb _ B.incl (A.v.const_le p.const), ← B.const_eq] at b
    have := le_of_mul_le_mul_left (a.trans ((φ.surplus _).trans b)) (div_pos p.size_pos q)
    simp only [Sys.hull_eq_div, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys, e]
    rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ σ.pos]
    linarith only [this, mul_le_mul_of_nonneg_right small q.le]
  rw [show l.sys (sys ⊤ Y') = sys ⊤ (l.fn.emb Y') from (Sys.map_sys _ (Class.top _) y).trans (congrArg (sys · _) l.fn.emb.map_top)]
  refine Base.Over.Hom.hull_pow_le (fun ε pos => ?_) (by simpa [exc, l.fn.emb.rk_eq y] using e) x q m
  obtain ⟨i, lt⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity) (show (2⁻¹ : ℝ) < 1 by norm_num)
  replace lt : 4 * 2⁻¹ ^ i ≤ ε := by linarith only [lt]
  obtain ⟨O, K, k, p, -, s, s'⟩ := h i
  have p' (E : A.Over) := Probe.map (B := A.self) p k E.incl
  have kb := B.incl.fn.field k
  have kn := N.incl.fn.field k
  obtain ⟨g, cg, off, co⟩ := B.v.rich.exists_isCompl_off (B.v.field_le_overfield_const kb) σ.countable (On.compl (p' B).on_K (σ.disjoint i).symm)
  obtain ⟨R, cr, dr, le, og⟩ : ∃ R : Set Site, R.Countable ∧ Disjoint R S ∧ ⋃ n, P n ⊆ R ∧ On R g :=
    have ⟨R, c, o⟩ := GaussianFoundations.exists_on g
    ⟨(⋃ n, P n) ∪ R \ S, (Set.countable_iUnion σ.countable_P).union (c.mono fun _ => And.left), dj.union_left disjoint_sdiff_self_left,
      Set.subset_union_left, On.inr (On.inter o off)⟩
  have big := Set.union_subset_union_right S le
  have big' := Set.union_subset_union_right S ((sub i).trans le)
  have fg := B.v.const_le cg
  have co' : IsCompl (r.fn.emb (B.incl.fn.emb K)) (r.fn.emb g) := .of_eq (by rw [← r.fn.emb.map_inf kb fg, co.inf_eq_bot, r.fn.emb.map_bot])
    (by rw [← r.fn.emb.map_sup kb fg, co.sup_eq_top, r.fn.emb.map_top])
  have oy := l.fn.emb.on y (On.compl o dr)
  refine ⟨S, R, C i, φ.left (φ.copy i), g, _, ⟨σ.countable.union cr, dr.symm, On.mono (σ.on_C i) big',
    φ.left.on (On.mono (oc i) big'), (φ.left.rk_eq _).trans (φ.rk_eq i), fun γ _ d o => φ.rises γ (fun _ => i)
      (fun _ _ n => (d n).mono (Set.image_mono big) (Set.image_mono big)) o⟩, On.compl σ.on dr, oy, cg,
    fun z => by simpa [show B.incl.fn.emb K = ⊤ by simpa [z] using co.sup_eq_top] using (p' B).pos, og, kb, On.mono (p' B).on_K ((sub i).trans le),
    le_top.trans co.symm.sup_eq_top.ge, le_top.trans co'.symm.sup_eq_top.ge,
    ((p' B).dist_inf_le (c B _) s (On.compl σ.on dr) ((sub i).trans le) og co).trans
      (mul_le_mul_of_nonneg_right lt (rk_nonneg _)), le_trans ?_ (mul_le_mul_of_nonneg_right lt (rk_nonneg _))⟩
  have := ((p' N).map kn l).dist_inf_le (l.fn.const (c N _)) (s'.map l.fn.emb (N.v.const_le (p' N).const) kn y (N.v.const_le (c N _))) oy
    ((sub i).trans le) (r.fn.emb.on fg og) ((same k).symm ▸ co')
  rwa [same k, l.fn_const, r.fn.emb.rk_eq fg] at this

theorem Base.Twist.exists_copy {F : A.Over} {𝓕 : Hodge.Family F.V} (t : Twist F 𝓕) {Y : t.lim.Ω.Sub Unit} {Z : ℕ → F.Ω.Sub Unit}
    (y : t.lim.v.field Y) (z : ∀ n, F.v.field (Z n)) (e : t.terms Y = ulim 𝓕.𝒰 Z) (s : S.Countable) (o : ∀ n, On S (Z n))
    (h : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∃ d : Spread F.consts S ∅ ε, F.v.const d.Q ∧ F.v.const d.map.graph ∧ d.Dense F.consts ⊤ ∧ d.Dense F.fns (Z n))
    {T α} (f : t.lim.v.tower.Fits T α) (lt : rk Y < 1) (d : 0 < δ) : letI X := t.lim.v.pad T α * sys ⊤ Y
    ∃ (N E : A.Over) (l : N.Hom E) (r : t.lim.Hom E) (X' : Sys N.Ω), FlatExt N.base ∧ X'.Over N.v.const N.v.field ∧
      (∀ Λ ≥ 0, X.hull t.lim.v.const Λ ≤ X'.hull N.v.const Λ + δ * Λ) ∧ ∀ (m : ℕ) (M : Sys t.lim.Ω), M.Over t.lim.v.const t.lim.v.field →
        ∀ Λ ≥ 0, (l.sys X' ^ m * r.sys M).hull E.v.const Λ ≤ (X ^ m * M).hull t.lim.v.const Λ := by
  have pos : 0 < exc ⊤ Y := by rwa [excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one, sub_pos]
  obtain ⟨W, S, P, C, σ, φ, eq⟩ := t.exists_hull_eq_hull_pad_mul y z e s o h f pos
  have := σ.pos
  obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one (show 0 < δ * exc ⊤ W / 5 by positivity) (show (2⁻¹ : ℝ) < 1 by norm_num)
  obtain ⟨N, E, l, r, X', flat, x, a, b⟩ := σ.exists_copy (δ := δ) ((A.self.upow 𝓕.𝒰).toMap (.uprod 𝓕.𝒰 t.emb))
    (FlatExt.diagonal (FieldUltraproduct.ultra 𝓕.𝒰 fun _ => A.k)) _ (φ n).choose_spec (by linarith only [small])
  refine ⟨N, E, l, r, X', flat, x, fun Λ q => (a Λ q).trans_eq' (by simpa only [mul_one] using eq 1 .one Λ q), fun m M x Λ q => ?_⟩
  have c' : Sys.Covers t.lim.v.const 0 (t.lim.v.pad T α * sys ⊤ Y) (sys ⊤ W) := fun M x Λ q => by rw [eq M x Λ q]; simp
  simpa only [mul_zero, zero_mul, add_zero] using (b m M x Λ q).trans <|
    c'.pow (f.over.mul (Sys.over_sys.2 ⟨Class.top _, y, pos⟩)) (Sys.over_sys.2 ⟨Class.top _, σ.mem, σ.pos⟩) m M ⟨x.source, trivial, x.pos⟩ Λ q

end SteinbergRankThree.Descent
