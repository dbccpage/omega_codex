import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.Monomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.BoundedSequenceFields
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.SymmetricSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass QuaternionForms Grand Grand.Variety FormsAsCovers.Powers Filter Topology
open Grand.Volume (Exact Rep sp)
open Grand.Toric (points)
open OpHom (ofFEmb)
open Submodule (span)
open scoped Pointwise Grand.Volume

theorem exists_tens {F : Type} [OpField F] {S T : Finset F} (h : Volume.Sep S T) : ∃ g : 𝔖, (∀ s ∈ S, g • s = ev s) ∧ ∀ t ∈ T, g • t = od t := by
  obtain ⟨⟨u, e⟩, v, o⟩ := And.intro (exists_move_on TestsBoundedBy.even S.countable_toSet) (exists_move_on TestsBoundedBy.odd T.countable_toSet)
  obtain ⟨g, a, b⟩ := Apart.exists_glue (x := ((↑) : S → F)) (y := ((↑) : T → F)) (g := u) (h := v)
    (pi_apart.2 fun s => (pi_apart.2 fun t : T => (h s s.2 t t.2).symm).symm)
    (pi_apart.2 fun s => (pi_apart.2 fun t => by simpa only [Pi.smul_apply, ← e s s.2, ← o t t.2] using! (evenEmbedding_apart_oddEmbedding s.1 t.1).symm).symm)
  exact ⟨g, fun s m => (congrFun a ⟨s, m⟩).trans (e s m).symm, fun s m => (congrFun b ⟨s, m⟩).trans (o s m).symm⟩

variable {L : Lin} [World L] [Arith L] {F : CoverField L} (𝓜 : F.Moderate) {𝓣 : F.Two} {d : ℕ} {P : Type} [FormsAsCovers.Graph.Meets d P] {W : Counted P} (H : W.Holds 𝓣) {ε : ℝ}

def bothPoles {V : Submodule ℚ W.E} (m : ∀ j, H.half j ∈ V) (G : Val V) : ℝ := ∑ j, max (G ⟨_, m j⟩) 0

theorem poles_add {V : Submodule ℚ W.E} (m : ∀ j, H.half j ∈ V) (s : ℝ) : H.poles 0 s (m 0) + H.poles 1 s (m 1) = (s.exp * Near.Diagonal.scale L) • bothPoles H m := by
  ext; simp [bothPoles, Source.Holds.poles, mul_add]

theorem eventually_below {t : ℚ} {N} (p : 0 < t) (b : (𝓣.isUnits_sq.monos (𝓜.sqStable 𝓣)).Below N (t • points halves)) :
    ∀ᶠ A in W.models, ∀ n (m : ∀ j, H.half j ∈ (A.piece n).V),
      Tendsto (fun i => H.hom '' N i) late ((A.piece n).chart.variety.sections ((t : ℝ) • bothPoles H m)) := by
  choose ι _ r a T g mono good using fun k : ℕ => exists_monomials 𝓜 𝓣 p b (Nat.one_div_pos_of_nat (n := k))
  have quot k i := W.eventually_quot (ψ := H.exp (r k i)) (a := fun n => ofFEmb H.emb (a k i n)) (let ⟨_, x, e⟩ := (mono k i).2; e ▸ H.mono x)
  filter_upwards [eventually_countable_forall.2 fun k => eventually_all.2 (quot k), H.eventually_tiny (Set.countable_range fun x : ℕ × ℕ => (T x.1 x.2 : Set (Op F.Sq)))]
    with A quot narrow n m U u
  set X := (A.piece n).chart.variety
  let exp : (Fin 2 → ℚ) →+ (A.piece n).V := H.exp.codRestrict _ fun r => by
    rw [show r = ∑ j, (-r j) • -Pi.single j 1 by ext j; fin_cases j <;> simp, map_sum]
    exact sum_mem fun j _ => by rw [map_rat_smul, map_neg]; exact Submodule.smul_mem _ _ (m j)
  have monomial k i {V} (v : V ∈ X.sections ((t : ℝ) • bothPoles H m)) : ∀ᶠ l in late, {H.hom (a k i l)} ∈ V := by
    rw [← add_zero (_ • _)] at v
    obtain ⟨V', v', mul⟩ := Near.Diagonal.eventually_lmul X v
    filter_upwards [(quot k i n (exp _).2).eventually mul] with l h
    have := h (X.x_mem_sections (φ := exp (r k i)) (fun G => (le_halves ((mem_halves p).1 (mono k i).1) (G.comp exp)).trans_eq
      (congrArg ((t : ℝ) * ·) (Finset.sum_congr rfl fun j _ => congrArg (max · 0) (congrArg G (Subtype.ext (map_neg H.exp _) : exp (-Pi.single j 1) = ⟨_, m j⟩))))) v')
    rw [Set.image_singleton] at this
    refine Set.mem_of_eq_of_mem (congrArg _ ?_) this
    rw [show X.x _ = W.x (H.exp (r k i)) from (A.piece n).x _, ← mul_assoc (W.x _), ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]; rfl
  obtain ⟨ε, ε0, V, v, W', w, cancel⟩ := Near.Diagonal.exists_cancel X u
  obtain ⟨_, z, near⟩ := Near.Diagonal.eventually_near X w
  rw [← add_zero (_ • _)] at near
  obtain ⟨V₁, v₁, V₂, v₂, mul⟩ := mem_prod_iff.1 (X.tendsto_tens near)
  obtain ⟨k₀, tiny⟩ := narrow n _ (inter_mem v v₂)
  obtain ⟨k, lt⟩ := exists_nat_one_div_lt (lt_min ε0 (Nat.one_div_pos_of_nat (n := k₀)))
  obtain ⟨V₃, v₃, range⟩ := Near.Diagonal.eventually_range X v₁ (Fintype.card (ι k))
  rw [mem_map]
  filter_upwards [good k, eventually_all.2 fun i => monomial k i v₃] with l ⟨⟨Z, S, row⟩, sep, σ, mem, y, small, den⟩ all
  replace tiny := tiny _ ⟨(k, l), rfl⟩ ⟨Z, S, row.1, row.2.1, row.2.2.1, row.2.2.2.trans (lt.le.trans inf_le_right)⟩
  have push {M x} (m : x ∈ sp (Op F.sqConsts.lin) M) : H.hom x ∈ span W.Kᵐᵒᵖ (H.hom '' M) := by
    simpa [sp] using map_mem_span_image₂ H.consts.toRingHom H.hom.toRingHom H.hom_const m
  replace range : H.hom '' Finset.image (a k · l) .univ ∈ V₁ := by
    convert range fun j => all ((Fintype.equivFin _).symm j)
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp']
    exact ((Fintype.equivFin (ι k)).symm.surjective.range_comp fun i => H.hom (a k i l)).symm
  obtain ⟨π, left, right⟩ := exists_tens (sep_image H.hom sep)
  refine cancel _ tiny.1 (H.hom '' ↑(Finset.image (a k · l) .univ * T k l)) (mul (Set.mk_mem_prod range tiny.2) π (y := 0) (Set.toFinite _) (by simpa using z.le) ?_)
    _ (push mem) (g k l) (y := H.hom y) (Set.toFinite _) (by rw [OpHom.rank_map, isUnit_iff_rank.1 den.unit]; linarith)
    ((H.hom.rank_map y).trans_le (small.trans (lt.le.trans inf_le_left))) ?_
  · rintro _ ⟨_, m, rfl⟩
    obtain ⟨x, i, y, j, rfl⟩ := Finset.mem_mul.1 m
    rw [map_mul, smul_mul', left _ (Finset.mem_image_of_mem _ i), right _ (Finset.mem_image_of_mem _ j)]
    exact Submodule.mem_sup_left (Submodule.subset_span (Set.mul_mem_mul ⟨_, ⟨x, i, rfl⟩, rfl⟩ ⟨_, ⟨y, j, rfl⟩, rfl⟩))
  · rintro _ ⟨s, m, rfl⟩
    replace m := Finset.smul_mem_smul_finset (a := g k l) m
    obtain ⟨x, i, e⟩ := den.mem _ m
    rw [← map_smul, ← map_mul, ← (sep_single.1 (sep_mono den.sep (Finset.singleton_subset_iff.2 m) le_rfl)).commute.eq]
    exact Submodule.mem_sup.2 ⟨_, push i, _, map_dvd H.hom e, by rw [← map_add, add_sub_cancel]⟩

include 𝓜 in
theorem eventually_stock (e : 0 < ε) : ∃ C : ℝ, ∀ᶠ A in W.models, ∀ n (m : ∀ j, H.half j ∈ (A.piece n).V), ∀ s > 0, ∃ b, ∀ {Y S}, IsInCountableFamilyOrbit F S → Rep F.sqConsts Y S → 1 ∈ S →
    F.sqSizes.Size Y s → ∃ (g : 𝔖) (X : ℕ → Sys F.Sq) (V : ℕ → _), (∀ T > 0, F.sqSizes.Within late X T b) ∧ (∀ n, Rep F.sqConsts (X n) (V n)) ∧ 1 ≤ V ∧
      Tendsto (fun i => H.hom '' V i) late ((A.piece n).chart.variety.sections ((C * s) • bothPoles H m)) ∧ ∀ᶠ i in late, Divides F.sqConsts ε (g • S) (V i) (V i) := by
  obtain ⟨δ, δ0, all⟩ := exists_below (𝓜.sqFactor 𝓣) isPolytope_halves (fun _ => by unfold halves; positivity) (one_pos.trans_eq (vol_halves 𝓜 𝓣).symm) e
  choose b all using all
  have := (countable_stock F).to_subtype
  choose X V within rep one below div using fun p : {p : ℤ × stock F // ∃ Y, Rep F.sqConsts Y p.2 ∧ 1 ∈ p.2.1 ∧ F.sqSizes.Size Y (2 ^ p.1 * δ)} =>
    all p.1.1 p.2.choose_spec.1 p.2.choose_spec.2.1 p.2.choose_spec.2.2
  refine ⟨2 / δ, (eventually_countable_forall.2 fun p => eventually_below 𝓜 H (by positivity) (below p)).mono fun A lim n m s s0 => ?_⟩
  obtain ⟨a, lo, hi⟩ := exists_mem_Ico_zpow (div_pos s0 δ0) one_lt_two
  refine ⟨b (a + 1), ?_⟩
  rintro Y _ ⟨S, mem, g, rfl⟩ r unit size
  let p : {p : ℤ × stock F // ∃ Y, Rep F.sqConsts Y p.2 ∧ 1 ∈ p.2.1 ∧ F.sqSizes.Size Y (2 ^ p.1 * δ)} :=
    ⟨(a + 1, ⟨S, mem⟩), Y, by simpa using r.copy g⁻¹, by simpa using Finset.inv_smul_mem_iff.2 unit, size.mono ((div_le_iff₀ δ0).1 hi.le)⟩
  refine ⟨g⁻¹, X p, V p, within p, rep p, one p, (lim p n m).mono_right (Pads.sections_mono _ fun G =>
    mul_le_mul_of_nonneg_right ?_ (by unfold bothPoles; positivity)), by simpa using div p⟩
  simp only [p]; push_cast; rw [zpow_add_one₀ two_ne_zero]; linear_combination 2 * lo

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {σ : SitedFieldEmbedding F.Sq Ω}

theorem Divides.exists_fraction {S V : Finset (Op F.Sq)} (h : IsGeneric k σ) {x} (m : x ∈ span (Op k.lin)ᵐᵒᵖ (ofFEmb σ '' S)) : Divides F.sqConsts ε S V V →
    ∃ (g : 𝔖) (a b : Op Ω), (∀ c ∈ [a, b], g • c ∈ span (Op k.lin)ᵐᵒᵖ (ofFEmb σ '' V)) ∧ IsUnit b ∧ x ⫫ b ∧ ‖x * b - a‖ ≤ ε := by
  rintro ⟨τ, mem, y, small, den⟩
  obtain ⟨f, const⟩ := exists_constHom (k₀ := F.sqConsts) (k := k) (σ := σ) fun ⟨C, _, e⟩ => e ▸ h.const C
  have push {M x} (m : x ∈ sp (Op F.sqConsts.lin) M) : ofFEmb σ x ∈ span (Op k.lin)ᵐᵒᵖ (ofFEmb σ '' M) := by simpa [sp] using map_mem_span_image₂ f (ofFEmb σ).toRingHom const m
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (Set.image_eq_range .. ▸ m)
  choose z inside w eq using fun s : S => den.mem s s.2
  obtain ⟨A, B, cA, cB, dis, oA, oB⟩ : ∃ A B : Set Site, A.Countable ∧ B.Countable ∧ Disjoint A B ∧ Lies A (fun s : S => s.1) ∧ Lies B τ := by
    obtain ⟨g, left, right⟩ := exists_tens den.sep
    obtain ⟨A, a, cA, oA⟩ := (lies_pi.2 fun s : S => inv_smul_smul g s.1 ▸ (left s s.2 ▸ lies_ev s.1 : Lies _ (g • s.1)).image g⁻¹).exists_countable
    obtain ⟨B, b, cB, oB⟩ := (inv_smul_smul g τ ▸ (right τ (by simp) ▸ lies_range_odd_oddEmbedding τ : Lies _ (g • τ)).image g⁻¹ : Lies _ τ).exists_countable
    exact ⟨A, B, cA, cB, (Set.disjoint_image_of_injective g⁻¹.injective (Set.disjoint_range_iff.2 TestsBoundedBy.even_ne_odd)).mono a b, oA, oB⟩
  obtain ⟨R, -, cR, oR⟩ := (Nominal.lies fun s => emb (Op k.lin) (Op Ω) (c s).unop).exists_countable
  obtain ⟨g, fix, far⟩ := GaussianFoundations.exists_copy cA cB (cA.union cR) dis
  have off := (ofFEmb σ).lies_iff.2 ((oB.image g).mono far.subset_compl_left)
  have on (s : S) := (oR.apply s).mono (Set.subset_union_right (s := A))
  refine ⟨g⁻¹, ∑ s, c s • ofFEmb σ (g • z s), ofFEmb σ (g • τ), ?_, (den.unit.map (MulSemiringAction.toRingHom _ _ g)).map _,
    ⟨_, (lying _ (A ∪ R)).sum_mem fun s _ => (lying _ _).mul_mem ((ofFEmb σ).lies_iff.2 ((oA.apply s).mono Set.subset_union_left)) (on s), off⟩, ?_⟩
  · simp only [List.forall_mem_cons, ← map_smul, inv_smul_smul, push mem, Finset.smul_sum]
    refine ⟨sum_mem fun s _ => ?_, by simp⟩
    convert Submodule.smul_mem _ (MulOpposite.op (g⁻¹ • (c s).unop)) (push (inside s)) using 1
    change g⁻¹ • (_ * emb (Op k.lin) (Op Ω) _) = _ * emb (Op k.lin) (Op Ω) _
    rw [smul_mul', map_smul, inv_smul_smul, MulOpposite.unop_op, map_smul]
  refine le_trans (le_of_eq_of_le (congrArg _ ?_) (rank_mul_le_left (ofFEmb σ (g • y)) (∑ s, c s • ofFEmb σ (g • w s)))) (by simpa using small)
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  change _ * emb (Op k.lin) (Op Ω) _ * _ - _ * emb (Op k.lin) (Op Ω) _ = _ * (_ * emb (Op k.lin) (Op Ω) _)
  rw [(Apart.commute ⟨_, on s, off⟩).right_comm, ← sub_mul, ← mul_assoc, ← map_mul, ← map_mul, ← map_sub, ← smul_mul', ← eq, smul_sub, smul_mul', (oA.apply s).fixed fix]

include 𝓜 in
theorem eventually_ratio [IsCover F] (e : 0 < ε) : ∃ C : ℝ, ∀ᶠ A in W.models, ∀ (Y : A.model.Over) n (m : ∀ j, H.half j ∈ (A.piece n).V), ∀ s > 0,
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {σ : SitedFieldEmbedding F.Sq Ω} (h : IsGeneric k σ) {J : Type} [Countable J] {𝒮 : Ultrafilter J}
      [Unbounded (𝒮 : Filter J)] {x : J → Op Ω}, (∀ᶠ j in 𝒮, Spanned k σ s ![x j]) → ∀ U : Set Site, U.Countable → ∃ (V : J → Finset (Op F.Sq)) (a b : J → Op Ω),
      Tendsto (fun j => Y.change.hom '' (H.hom '' V j)) 𝒮 ((Y.variety n).sections ((C * s) • bothPoles H m)) ∧
      (∀ c ∈ [a, b], h.seqs 𝒮 (ultraproductOpHom 𝒮 c).graph ∧ ∀ᶠ j in 𝒮, ∃ g : 𝔖, g • c j ∈ span (Op k.lin)ᵐᵒᵖ (ofFEmb σ '' V j)) ∧
      ∀ᶠ j in 𝒮, IsUnit (b j) ∧ Lies Uᶜ (b j) ∧ ‖x j * b j - a j‖ ≤ ε := by
  refine (eventually_stock 𝓜 H e).imp fun C all => all.mono fun A all Y n m s s0 Ω _ _ _ k _ σ h J _ 𝒮 _ x spanned U cU => ?_
  obtain ⟨β, all⟩ := all n m s s0
  have copy {S : Finset (Op F.Sq)} {x} (g : 𝔖) (m : x ∈ span (Op k.lin)ᵐᵒᵖ (ofFEmb σ '' S)) : g • x ∈ span (Op k.lin)ᵐᵒᵖ (ofFEmb σ '' ↑(g • S)) := by
    refine Submodule.span_mono ?_ (map_mem_span (MulSemiringAction.toRingHom _ (Op k.lin) g) (DistribSMul.toAddMonoidHom _ g) (by simp) m)
    rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
    exact ⟨g • s, Finset.smul_mem_smul_finset m, map_smul ..⟩
  let 𝓖 : Filter (Set W.F) := (A.piece n).chart.variety.sections ((C * s) • bothPoles H m)
  have : 𝓖.IsCountablyGenerated := (fun (X : Pads W.K (A.piece n).V) D => (inferInstance : (X.sections D).IsCountablyGenerated)) _ _
  obtain ⟨p, lim⟩ := Free.exists_tendsto (l := 𝒮.1) (α := fun _ => Sys F.Sq × Finset (Op F.Sq) × Op Ω × Op Ω)
    (ℓ := 𝓖 ×ˢ (⨅ T : ℕ, 𝓟 {X | F.sqSizes.tilt X (T + 1) ≤ β}) ×ˢ 𝓟 {q : Prop | q})
    (fun j p => (H.hom '' p.2.1, p.1, Rep F.sqConsts p.1 p.2.1 ∧ 1 ∈ p.2.1 ∧ (∀ c ∈ [p.2.2.1, p.2.2.2], ∃ g : 𝔖, g • c ∈ span (Op k.lin)ᵐᵒᵖ (ofFEmb σ '' p.2.1)) ∧
      IsUnit p.2.2.2 ∧ Lies Uᶜ p.2.2.2 ∧ ‖x j * p.2.2.2 - p.2.2.1‖ ≤ ε)) fun O o => spanned.mono fun j ⟨Z, S, stock, size, r, one, mem⟩ => by
    obtain ⟨g, X, V, within, rep, unit, sec, div⟩ := all stock.1 r one size
    obtain ⟨i, good, div⟩ := ((sec.prodMk (((tendsto_iInf.2 fun T : ℕ => tendsto_principal.2 (Eventually.mono (within (T + 1) (by positivity)) fun _ => And.right)) :
      Tendsto X _ (⨅ T : ℕ, 𝓟 {X | F.sqSizes.tilt X (T + 1) ≤ β})).prodMk (tendsto_principal.2 (.of_forall fun _ => trivial) :
      Tendsto (fun _ => True) _ (𝓟 {q : Prop | q})))).eventually_mem o |>.and div).exists
    obtain ⟨π, a, b, inside, u, apart, near⟩ := div.exists_fraction h (copy (x := x j) g (mem 0))
    obtain ⟨R, R', cR, cR', dis, oR, oR'⟩ := (Op.apart_iff.1 (inv_smul_smul g (x j) ▸ apart.smul g⁻¹)).exists_countable
    obtain ⟨f, fix, far⟩ := GaussianFoundations.exists_copy cR cR' cU dis
    refine ⟨(X i, V i, f • g⁻¹ • a, f • g⁻¹ • b), Set.mem_of_eq_of_mem (congrArg (_, _, ·) (eq_true ⟨rep i, Finset.one_subset.1 (unit i), ?_,
      by simpa [isUnit_iff_rank] using u, ((Op.lies_iff.2 oR').image f).mono far.subset_compl_left, ?_⟩)) good⟩
    · simp only [List.forall_mem_cons] at inside ⊢
      exact ⟨⟨π * g * f⁻¹, by simpa [mul_smul] using inside.1⟩, ⟨π * g * f⁻¹, by simpa [mul_smul] using inside.2.1⟩, by simp⟩
    · dsimp only
      rwa [← (Op.lies_iff.2 oR).fixed fix, ← smul_mul', ← smul_sub, rank_smul, ← inv_smul_smul g (x j), ← smul_mul', ← smul_sub, rank_smul]
  have good := tendsto_principal.1 lim.snd.snd
  have key {c : J → Op Ω} (m : ∀ j, c j ∈ [(p j).2.2.1, (p j).2.2.2]) :
      h.seqs 𝒮 (ultraproductOpHom 𝒮 c).graph ∧ ∀ᶠ j in 𝒮, ∃ g : 𝔖, g • c j ∈ span (Op k.lin)ᵐᵒᵖ (ofFEmb σ '' (p j).2.1) := by
    refine ⟨graph_ultraproductOpHom 𝒮 c ▸ (isBounded 𝒮 (fun _ => h) fun _ => one_pos).mem fun δ q => ?_, good.mono fun j h => h.2.2.1 _ (m j)⟩
    obtain ⟨T, big⟩ := exists_nat_ge (β / δ)
    refine ⟨T + 1, by positivity, ?_⟩
    filter_upwards [good, tendsto_principal.1 (tendsto_iInf.1 lim.snd.fst T)] with j ⟨r, one, mem, _⟩ (low : F.sqSizes.tilt (p j).1 _ ≤ _)
    obtain ⟨g, mem⟩ := mem _ (m j)
    exact ⟨(p j).1, _, by rw [mul_one]; linarith [(div_le_iff₀ q).1 big], r.copy g⁻¹, Finset.mem_smul_finset.2 ⟨1, one, smul_one _⟩, _, copy g⁻¹ mem, by simpa using q.le⟩
  exact ⟨(p · |>.2.1), (p · |>.2.2.1), (p · |>.2.2.2), (((A.piece n).chart.toPadding.change Y.change).tendsto_sections _).comp lim.fst,
    List.forall_mem_cons.2 ⟨key (by simp), List.forall_mem_singleton.2 (key (by simp))⟩, good.mono fun _ h => h.2.2.2⟩

end FormsAsCovers.Summit.Closed
