import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.NarrowParts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Sections
noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal FormsAsCovers.Summit.Prime
open Grand.Volume (ofMap)
open OpHom (ofFEmb)
open Submodule (span)
open scoped Pointwise Grand.Volume

section
variable {K K' F E : Type} [OpField K] [OpField K'] [OpField F] [AddCommGroup E] [Module ℚ E] {d : ℕ}

theorem Prime.exists_inverse (j : K' →ₒ K) (onto : Function.Surjective j) : ∃ i : K →ₒ K', (∀ a, j (i a) = a) ∧ ∀ a, i (j a) = a :=
  let e := RingEquiv.ofBijective j ⟨j.injective, onto⟩
  have h : ∀ a, j (e.symm a) = a := e.apply_symm_apply
  ⟨⟨e.symm, fun g a => j.injective (by simp [h]), fun a => by simpa [h] using (j.rank_map (e.symm a)).symm⟩, h, e.symm_apply_apply⟩

theorem Prime.hasPoints_of_onto [Consts K F] [Consts K' F] [h : HasPoints K F] (i : K →ₒ K') (onto : Function.Surjective i) (e : ∀ a, emb K' F (i a) = emb K F a) :
    HasPoints K' F where
  out g T x c f := let ⟨θ, u, l, k⟩ := h.out g T x c f; ⟨i θ, u.map i, by simpa, fun n => by have := k n; change emb K' F _ * _ = _ * emb K' F _; rwa [e]⟩
  points := by
    obtain ⟨Ω, U, p, k⟩ := h.points
    have lim {f : Ω → K} (t : Tendsto f U (𝓝 0)) : Tendsto (i <| f ·) U (𝓝 0) := (i.continuous.tendsto' 0 0 (map_zero i)).comp t
    exact ⟨Ω, U, (i <| p · ·), onto.forall.2 fun a => by simpa [e] using lim (k.const a), fun s t => by simpa using lim (k.add s t), fun s t => by simpa using lim (k.mul s t),
      fun g s => by simpa using lim (k.smul g s), fun s => (k.lies s).of fun g f => funext fun ω => (map_smul i ..).symm.trans (congrArg i (congrFun f ω))⟩

theorem Prime.exists_divides {ι : Type} (s : Finset ι) (a : ι → F) : ∃ y : F, ‖y‖ ≤ ∑ i ∈ s, ‖a i‖ ∧ ∀ i ∈ s, y ∣ a i := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons i s _ ih =>
    obtain ⟨y, l, h⟩ := ih
    obtain ⟨z, u, v, k⟩ := exists_gcd (a i) y
    exact ⟨z, by grw [k, l, Finset.sum_cons], (Finset.forall_mem_cons ..).2 ⟨⟨_, u.symm⟩, fun j m => .trans ⟨_, v.symm⟩ (h j m)⟩⟩

theorem Prime.eventually_multiples (X : Variety K E d) {D U} (h : U ∈ X.sections D) : ∃ ε > 0, ∀ᶠ N in X.sections D, ∀ {m n : ℕ} {r : Fin m → X.F} {b : Fin m → K} {z y : X.F},
    (∀ l, r l ∈ N) → n ≤ m → n * ‖y‖ ≤ ε → (∀ j l, emb K X.F (b j) * r l = if j = l then z - y else 0) → ∀ a : Fin n → K, Set.range (emb K X.F <| a ·) * {z} ∈ U := by
  obtain ⟨ε, p, near⟩ := Diagonal.eventually_near X h
  obtain ⟨V, v, mul⟩ := Diagonal.eventually_lmul X (D := 0) (D' := D) (by rwa [zero_add])
  refine ⟨ε, p, mul.mono fun N k m n r b z y mem le small e a => ?_⟩
  obtain ⟨w, l, dvd⟩ := exists_divides .univ fun l => emb K X.F (a l) * y
  let c := ∑ l, a l * b (l.castLE le)
  refine k (s := emb K X.F c) (X.one_mem_sections (X.eventually_span v) 1 _ (by simp) (by simpa [← Set.singleton_one, Submodule.mem_span_singleton] using ⟨c, rfl⟩)) 1 (y := w)
    (Set.toFinite _) (l.trans ((Finset.sum_le_sum fun _ _ => rank_mul_le_right ..).trans (by simpa))) ?_
  rw [Set.mul_singleton, Set.forall_mem_image, Set.forall_mem_range]
  refine fun l => Submodule.mem_sup.2 ⟨_, Submodule.subset_span ⟨_, mem (l.castLE le), rfl⟩, _, dvd l (by simp), ?_⟩
  simp [c, Finset.sum_mul, mul_assoc, e, mul_sub]
end

variable {L : Lin} [World L] [Arith L] {F : CoverField L} {d : ℕ} {𝓣 : F.Two} {S : Set (Op F.lin)}
local notation "𝕜" => Op F.sqConsts.lin

structure Source.Holds (W : Source d) (𝓣 : F.Two) where
  emb : SitedFieldEmbedding F.Sq W.Ω
  const {ι : Type} [Finite ι] (A : W.Ω.Sub ι) : W.k A ↔ ∃ C, F.sqConsts C ∧ emb C = A
  tiny {δ R} : 0 ≤ δ → Variety.Cover.Tiny F.sqSizes (δ / 2) R → W.𝓚.smallness.TinySet δ (insert 1 (ofFEmb emb '' R))
  exp : (Fin 2 → ℚ) →+ W.E
  mono {r a} : 𝓣.isUnits_sq.Agrees r a → W.monos.Mono (exp r) fun i => ofFEmb emb (ofMap (a i).1)

namespace Source.Holds
section
variable {W : Source d} (H : W.Holds 𝓣)

def consts : 𝕜 →ₒ W.K := ofFEmb ((H.emb.comp F.sqConsts.incl).codRestrict W.k fun _ _ C => (H.const _).2 ⟨_, SubField.incl_mem _ C, rfl⟩)

theorem emb_consts (a) : Variety.emb W.K (Op W.Ω) (H.consts a) = ofFEmb H.emb (Variety.emb 𝕜 _ a) := Op.graph_inj.1 (by simp [consts, Variety.emb, Consts.hom])

theorem onto : Function.Surjective H.consts := fun a => by
  obtain ⟨C, m, k⟩ := (H.const _).1 ((Volume.const_iff W.k).2 ⟨a, rfl⟩)
  obtain ⟨x, rfl⟩ : ∃ x : Op F.Sq, x.graph = C := ((range_graph_iff H.emb).1 ⟨C, trivial, k⟩).imp fun _ e => H.emb.isometry.injective (by rw [k, ← e, graph_ofFEmb])
  obtain ⟨b, rfl⟩ := (Volume.const_iff F.sqConsts).1 m
  exact ⟨b, OpHom.injective _ ((H.emb_consts b).trans (Op.graph_inj.1 ((graph_ofFEmb ..).trans k)))⟩

abbrev hom : Op F.Sq →ₒ W.F := (Variety.emb (Op W.Ω) W.F).comp (ofFEmb H.emb)

theorem hom_const (a) : H.hom (Variety.emb 𝕜 _ a) = Variety.emb W.K W.F (H.consts a) := by rw [OpHom.comp_apply, ← emb_consts, W.scalars.adjoins.tower]

def half (j : Fin 2) : W.E := -H.exp (Pi.single j 1)
end

variable {P : Type} [FormsAsCovers.Graph.Meets d P] {W : Counted P} (H : W.Holds 𝓣)

theorem eventually_tiny {𝓡 : Set (Set (Op F.Sq))} (c : 𝓡.Countable) : ∀ᶠ A in W.models, ∀ n, ∀ U ∈ (A.piece n).chart.variety.sections 0,
    ∃ k : ℕ, ∀ R ∈ 𝓡, Variety.Cover.Tiny F.sqSizes (1 / (k + 1)) R → H.hom '' R ∈ U := by
  filter_upwards [W.eventually_narrows (c.image fun R => (0, ·) '' (ofFEmb H.emb '' R))] with A h n U u
  obtain ⟨δ, p, l⟩ := (h n).sections u
  refine (exists_nat_one_div_lt (half_pos p)).imp fun k lt R m ⟨X, S, r⟩ => ?_
  have := l _ ⟨R, m, rfl⟩ (Set.forall_mem_image.2 fun _ _ => zero_mem _)
    (thinFor_zero ((H.tiny p.le ⟨X, S, r.1, r.2.1, r.2.2.1, r.2.2.2.trans lt.le⟩).subset (Set.subset_insert ..)))
  rwa [term_zero, Set.image_image] at this

theorem eventually_poles {j : Fin 2} {s s' ξ : ℝ} (e : ∀ A : F.lin.Sub (Unit ⊕ Unit), F.flows s s' (![F.leg₁, F.leg₂] j A) = ![F.leg₁, F.leg₂] j (F.flow ξ A)) {q : ℚ} (z : 0 < q) :
    ∀ᶠ A in W.models, ∀ n (m : H.half j ∈ (A.piece n).V), Tendsto (fun i => {H.hom (ofFEmb (F.flows s s') (ofFEmb (![F.leg₁, F.leg₂] j) (power 𝓣 q i)⁻¹.1))}) late
      ((A.piece n).chart.variety.sections ((q : ℝ) • fun G => ξ.exp * scale L * max (G ⟨_, m⟩) 0)) := by
  have pos : 0 < q * scale L := mul_pos (mod_cast z) scale_pos
  let a (i) := Auto.hom (F.flows s s').toHom (Auto.hom (![F.leg₁, F.leg₂] j).toHom (InvertibleMatrixClass.emb (F.flow (q * scale L).log) (𝓣.x i)).rep)
  choose r m r0 le agrees tiny using fun k : ℕ => exists_rational_power (𝓣 := 𝓣) (j := j) (a := a) (mul_pos ξ.exp_pos pos) (fun i => by
    obtain ⟨x, h⟩ := (𝓣.x i).exists_rep
    simp only [a, ← InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.matrixClass_rep, CoverField.Two.legs, ← InvertibleMatrixClass.emb_comp]
    rw [← h, InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.emb_matrixClass, matrixClass_eq_iff]
    exact ⟨1, by
      rw [Auto.graph_hom, Auto.graph_hom]; generalize x.1.graph = X; simp [e, Real.log_mul ξ.exp_ne_zero pos.ne']; fin_cases j <;> simp⟩) (Nat.one_div_pos_of_nat (n := k))
  filter_upwards [eventually_countable_forall.2 fun k => W.eventually_quot (H.mono (agrees k).inv),
    H.eventually_tiny (Set.countable_range fun x : ℕ × ℕ => {ofMap ((a x.2)⁻¹ * m x.1 x.2).1})] with A quot narrow n mem U u
  set X := (A.piece n).chart.variety
  rw [mem_map]
  rw [← zero_add (_ • _)] at u
  obtain ⟨V, v, u⟩ := Diagonal.eventually_lmul X u
  rw [← zero_add (_ • _)] at u
  obtain ⟨V', v', u⟩ := Diagonal.eventually_lmul X u
  obtain ⟨k, h⟩ := narrow n V v
  have eq : H.exp (-(r k • Pi.single j 1)) = r k • H.half j := by rw [map_neg, map_rat_smul, half, smul_neg]
  filter_upwards [tiny k, (quot k n (eq ▸ Submodule.smul_mem _ _ mem)).eventually_mem v'] with i t x
  have := X.x_mem_sections (φ := r k • ⟨_, mem⟩) (fun G => by
    have : (0 : ℝ) < r k := mod_cast r0 k
    grw [Val.map_rat, le_max_left (G ⟨_, mem⟩) 0, le k]; exact le_of_eq (by simp; ring)) u x (by simpa only [Set.image_singleton] using h _ ⟨(k, i), rfl⟩ t)
  simp only [Set.image_singleton] at this
  refine Set.mem_preimage.2 (Set.mem_of_eq_of_mem (congrArg _ ?_) this)
  rw [← (X.commute_x _ _).eq, show X.x _ = _ from (A.piece n).x _, ← mul_assoc (W.x _), ← AddChar.map_add_eq_mul, eq, Submodule.coe_smul, add_neg_cancel,
    AddChar.map_zero_eq_one, one_mul]
  refine .trans (congrArg _ ?_) (map_mul H.hom _ (ofMap ((m k)⁻¹ i).1))
  rw [← map_mul, ← Units.val_mul, Pi.inv_apply, mul_inv_cancel_right]
  exact Op.graph_inj.1 (by simp [a, Diagonal.power, ← map_inv, Auto.val_hom])

def poles (j : Fin 2) (s : ℝ) {V : Submodule ℚ W.E} (m : H.half j ∈ V) (G : Val V) : ℝ := s.exp * scale L * max (G ⟨_, m⟩) 0

theorem eventually_symmetric_section_mem (B : Diagonal.Base 𝓣 S) (s s' : ℝ) : ∀ᶠ A in W.models, ∀ (Y : A.model.Over) n (m : ∀ j, H.half j ∈ (A.piece n).V) ⦃w⦄, 0 ≤ w → w ≤ B.cells.top →
    ∀ U ∈ (Y.variety n).sections (w.1 • H.poles 0 s (m 0) + w.2 • H.poles 1 s' (m 1)), ∀ᶠ i in B.cells.thin, ∀ ⦃k : ℕ⦄ (a : Fin k → Y.K), k * ‖B.cells.p i‖ ≤ 1 →
      Set.range (Variety.emb Y.K Y.F <| a ·) * {Y.change.hom (H.hom (ofFEmb (F.flows s s') (B.cells.pad i w)))} ∈ U := by
  choose t ht h using fun k : ℕ => exists_tiny_pads B s s' (Nat.one_div_pos_of_nat (n := k))
  choose R h using fun k => (h k).choice
  filter_upwards [H.eventually_tiny (Set.countable_range fun x : ℕ × ℕ × ℕ => R x.1 x.2),
    eventually_countable_forall.2 fun q : Set.Ioi (0 : ℚ) => (H.eventually_poles (j := 0) (F.flows_leg₁ s s') q.2).and (H.eventually_poles (j := 1) (F.flows_leg₂ s s') q.2)]
    with A narrow pole Y n m w w0 top U u
  obtain ⟨j, a, b⟩ := exists_inverse H.consts H.onto
  let _ : Consts 𝕜 W.F := ⟨(Variety.emb W.K W.F).comp H.consts⟩
  have const (c) : Variety.emb 𝕜 W.F (j c) = Variety.emb W.K W.F c := congrArg (Variety.emb W.K W.F) (a c)
  have := hasPoints_of_onto j (fun c => ⟨_, b c⟩) const
  let c : Change W.K W.F 𝕜 W.F := .ofOnto j (.id _) (const · |>.symm) fun c => ⟨_, b c⟩
  set C := (A.piece n).chart
  have same : C.toPadding.map c.hom = C.toPadding := by cases C.toPadding; simpa [Padding.map] using ⟨rfl, funext fun _ => Set.image_id _⟩
  let X := Chart.variety (K := 𝕜) ⟨C.toPadding, same ▸ (C.map c).axioms, same ▸ (C.map c).even, C.numbers, same ▸ (C.map c).vol_eq⟩
  have le (D) : C.variety.sections D ≤ X.sections D := by
    have : Tendsto (c.hom '' ·) _ (((C.toPadding.map c.hom).pads 𝕜).sections D) := (C.toPadding.change c).tendsto_sections D
    rw [same] at this; exact this.congr Set.image_id
  let φ := H.hom.comp (ofFEmb (F.flows s s'))
  have fix (a) : φ (Variety.emb 𝕜 _ a) = Variety.emb 𝕜 W.F a := (congrArg H.hom (ofFEmb_const (flows_const s s') a)).trans (H.hom_const a)
  have pos {j s} : 0 ≤ H.poles j s (m j) := fun _ => mul_nonneg (mul_pos s.exp_pos scale_pos).le le_sup_right
  have late := B.isTailTerm_base_cells (X := X) (φ := φ) fix ⟨pos, fun q z => ((pole ⟨q, z⟩).1 n (m 0)).mono_right (le _)⟩ ⟨pos, fun q z => ((pole ⟨q, z⟩).2 n (m 1)).mono_right (le _)⟩ fun U u => by
    obtain ⟨ε, z, near⟩ := eventually_multiples X u
    refine (narrow n _ (le 0 near)).elim fun k mem => ⟨t k, ht k, ((h k).and (B.seed.tiny z)).mono fun i ⟨⟨tiny, M, r, b, y, big, small, e⟩, p⟩ l a few => ?_⟩
    have z := B.seed.pos i
    convert mem _ ⟨(k, i), rfl⟩ tiny (r := (H.hom <| r ·)) (b := b) (z := φ (B.cells.pad i (t k, t k))) (y := Variety.emb 𝕜 W.F y * φ (B.cells.pad i (t k, t k)))
      (fun l => ⟨_, (r l).2, rfl⟩) (Nat.cast_le.1 (le_of_mul_le_mul_right (few.trans big) z)) (by grw [rank_mul_le_left, OpHom.rank_map, small, sq, ← mul_assoc, few, one_mul, p])
      (fun j l => by have := congrArg H.hom (e j l); rwa [apply_ite H.hom, map_zero, map_sub, map_mul, map_mul H.hom, hom_const, hom_const] at this) a
    simp only [Set.mul_singleton, ← Set.range_comp', map_mul φ (Variety.emb _ _ _), fix]; rfl
  obtain ⟨ε, z, near⟩ := eventually_multiples (Y.variety n) u
  let c' : Change 𝕜 W.F Y.K Y.F := (Change.ofOnto H.consts (.id _) (fun _ => rfl) H.onto).trans Y.change
  refine (late w0 top _ ((C.toPadding.change c').tendsto_sections _ near)).mono fun i h k a few => ?_
  obtain ⟨D, -⟩ := Cells.exists_copies (B.cells.idem_p i) few Set.countable_empty (by simpa using Nominal.lies _)
  refine h D.a few (b := (c'.j <| D.b ·)) (y := 0) (fun l => ⟨_, ⟨l, rfl⟩, rfl⟩) le_rfl (by simpa using z.le) (fun j l => ?_) a
  change Variety.emb Y.K Y.F _ * c'.hom _ = if _ then c'.hom (φ _) - 0 else 0
  rw [← c'.const, ← fix, ← map_mul, ← map_mul, ← mul_assoc, ← map_mul, D.mul]
  split
  exacts [by rw [Cells.pad, ← mul_assoc, B.seed.target, sub_zero], by simp]

end Source.Holds
end FormsAsCovers.Summit
