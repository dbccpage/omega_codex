import Gln.GaussianModel.SteinbergForms.Descent.Transport.HardFlags.OperatorMeans
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Matrix
import Gln.GaussianModel.MaassForms.RichFields.Mixture

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Lin.Sub Maass Finset

variable {L L' : Lin} [Tensor L] [Tensor L'] {α ι κ : Type} [Fintype α] [Finite ι] [Finite κ] {P Z S : Set Site}

omit [Tensor L] in
theorem mem_of_prod {Q : Class L} {X : L.Sub ι} {Y : L.Sub κ} (h : Q (X.prod Y)) : Q X ∧ Q Y :=
  ⟨by simpa using Q.map (f := .fst) h, by simpa using Q.map (f := .snd) h⟩

omit [Tensor L] in
theorem mem_of_pi {Q : Class L} {X : κ → L.Sub ι} (h : Q (.pi X)) (a) : Q (X a) := by
  classical
  convert Q.map (f := .pull (a, ·)) h
  exact le_antisymm (fun x m => ⟨fun p => if p.1 = a then x p.2 else 0, Lin.Sub.mem_pi.2 fun b => by by_cases b = a <;> simp [*], by simp⟩)
    (map_le_iff.2 fun x m => by simpa using Lin.Sub.mem_pi.1 m a)

variable (L α P Z) in
structure Mean where
  Q : Partition L α
  θ : Op L
  unit : IsUnit θ
  on_Q : Q.In (On (P ∪ Z)ᶜ)
  on_θ : On Zᶜ θ.graph

namespace Mean
variable (m : Mean L α P Z) {X Y : α → L.Sub ι} {C : L.Sub ι} {c : ℝ}

def of (X : α → L.Sub ι) : L.Sub ι := Op.turnEmb m.unit (m.Q.mix X)

theorem off (x : On (P ∪ Z) C) : m.Q.Off C := m.on_Q.off_compl x

theorem of_inf : m.of (fun a => X a ⊓ Y a) = m.of X ⊓ m.of Y := by simp only [of, m.Q.mix_inf, Hom.map_inf]
theorem of_comap (f : Mat κ ι) : m.of (fun a => (X a).comap f) = (m.of X).comap f := by simp only [of, m.Q.mix_comap, Hom.map_comap]

theorem of_const (o : On Z C) : m.of (fun _ => C) = C := by
  rw [of, m.Q.mix_const (m.off (On.inr o))]
  refine eq_of_le_of_rk_le (fun v h => ?_) (Emb.rk_eq ..).ge
  obtain ⟨v, k, rfl⟩ := Op.mem_turn_graph.1 h; exact Op.apply_mem (On.indep_compl o m.on_θ) k

theorem on_of (s : S ⊆ Z) (x : ∀ a, On Sᶜ (X a)) : On Sᶜ (m.of X) :=
  (On _).pack ((On _).packAlong (On.mono m.on_θ (by sites))) ((On _).left ((m.on_Q.subset (by sites)).mix x))

def map (e : SitedFieldEmbedding L L') : Mean L' α P Z := ⟨m.Q.image e.toEmb, m.θ.map e.toHom, m.unit.map (Op.mapHom _), m.on_Q.emb e, by simpa using e.on m.on_θ⟩

theorem map_of (e : SitedFieldEmbedding L L') : e (m.of X) = (m.map e).of fun a => e (X a) := by
  simp only [of, map, Op.turnEmb_apply, ← m.Q.map_mix, Op.graph_map]; simp [turn]

variable (x : ∀ a, On (P ∪ Z) (X a)) (y : ∀ a, On (P ∪ Z) (Y a))
include x

theorem of_map (f : Mat ι κ) : m.of (fun a => (X a).map f) = (m.of X).map f := by simp only [of, m.Q.mix_map f fun a => m.off (x a), Hom.map_map]
theorem rk_of : rk (m.of X) = ∑ a, rk (m.Q a) * rk (X a) := (Emb.rk_eq ..).trans (m.Q.rk_mix fun a => m.off (x a))
theorem rk_le (h : ∀ a, rk (X a) ≤ c) : rk (m.of X) ≤ c := (m.rk_of x).trans_le (m.Q.mean_le fun a _ => h a)
theorem le_rk (h : ∀ a, c ≤ rk (X a)) : c ≤ rk (m.of X) := (m.Q.le_mean fun a _ => h a).trans (m.rk_of x).ge

include y

theorem of_sup : m.of (fun a => X a ⊔ Y a) = m.of X ⊔ m.of Y := by simp only [of, m.Q.mix_sup (fun a => m.off (x a)) fun a => m.off (y a), Hom.map_sup]

theorem excess_mean_le (h : ∀ a, m.Q a ≠ ⊥ → exc (X a) (Y a) ≤ c) : exc (m.of X) (m.of Y) ≤ c := by
  rw [of, of, Emb.excess_hom_eq, m.Q.excess_mix₂ (fun a => m.off (x a)) fun a => m.off (y a)]; exact m.Q.mean_le h

theorem dist_le (h : ∀ a, dist (X a) (Y a) ≤ c) : dist (m.of X) (m.of Y) ≤ c :=
  (Emb.dist_eq ..).trans_le (m.Q.dist_mix_le (fun a => m.off (x a)) (fun a => m.off (y a)) h)

end Mean

variable [Complete L] [IsRich L] [Products L]

omit [IsRich L] in
theorem exists_partition [Fintype ι] {p : α → Op L} (h : CompleteOrthogonalIdempotents p) {A : α → ι → ι → Op L} (c : ∀ a i j, Commute (A a i j) (p a)) :
    ∃ Q : Partition L α, (∀ a, Q a = (p a).range) ∧ Q.mix (fun a => Op.null (A a)) = Op.null fun i j => ∑ a, A a i j * p a := by
  classical
  have s {κ : Type} (v : κ → L.M) : ∑ a, (fun i => p a (v i)) = v := by ext; simp [← Op.sum_apply, h.complete]
  let Q : Partition L α := ⟨fun a => (p a).range, top_unique fun v _ => s v ▸ sum_mem fun a m => le_sup (f := fun a => (p a).range) m (by simp),
    by simp [← RamanujanBound.Pigeon.norm_sum_orthogonal h.1, h.complete]⟩
  refine ⟨Q, fun _ => rfl, Lin.Sub.ext fun v => ?_⟩
  conv_lhs => rw [← s v, Q.sum_mem_mix (by simp [Q])]
  simp only [Op.mem_null, ← Op.mul_apply, (c _ _ _).eq]
  simp only [Op.sum_apply, Op.mul_apply, sum_comm (γ := ι), ← map_sum]
  refine ⟨fun k i => by simp only [k, sum_const_zero], fun k a i => ?_⟩
  have := congrArg (p a) (k i)
  rwa [map_sum, Fintype.sum_eq_single a fun b n => by rw [← Op.mul_apply, h.ortho n.symm, Op.zero_apply], Op.idem_apply (h.idem a), map_zero] at this

theorem exists_means (sep : HardSubspace₂.Separating (⊤ : Class L)) (ι : Type) [Finite ι] {η : ℝ} (pos : 0 < η) :
    ∃ R, ∀ {P Z : Set Site} (X : Fin R → L.Sub ι), P.Countable → Z.Countable → Disjoint P Z → (∀ a, On P (X a)) →
      ∃ m : Bool → Mean L (Fin R) P Z, (∀ a, (m true).Q a = ⊥ ∨ (m false).Q a = ⊥) ∧ dist ((m true).of X) ((m false).of X) ≤ η := by
  have := Fintype.ofFinite ι
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt pos (2 * Fintype.card (ι × ι))
  obtain ⟨R, H⟩ := exists_conjugating sep (ι × ι) δ0
  refine ⟨R, fun {P Z} X cP cZ d o => ?_⟩
  choose A e using fun a => Op.exists_null (X a)
  choose S cS oS using fun t : _ × _ × _ => exists_lies (A t.1 t.2.1 t.2.2)
  obtain ⟨p, φ, idem, off, apart, unit, near⟩ := H (fun t a => A a t.1 t.2) (cP.union (Set.countable_iUnion cS))
  choose Q eQ mix using fun b => exists_partition (idem b) (A := A) fun a i j =>
    (((oS (a, i, j)).mono ((Set.subset_iUnion S _).trans Set.subset_union_right)).apart (off b a) disjoint_compl_right).commute
  simp only [e] at mix
  have oQ (b a) : On Pᶜ (Q b a) := eQ b a ▸ (On _).map (Op.lies_iff.1 ((off b a).mono (by simp)))
  obtain ⟨g, T, fix, -, -, dT, oT⟩ := exists_perm_fresh cP cZ (φ.graph.prod (.pi fun t : Bool × Fin R => Q t.1 t.2))
  simp only [Lax.map_prod, Lax.map_pi] at oT
  replace oT := (mem_of_prod oT).imp_right mem_of_pi
  have oQ' (b) : ((Q b).image (perm g)).In (On (P ∪ Z)ᶜ) := fun a => On.mono (On.inter (oT.2 (b, a)) (On.image (oQ b a) g)) <| by
    rw [Set.image_compl_eq g.bijective, Set.EqOn.image_eq_self fix]; sites
  have oφ : On Zᶜ (g • φ).graph := by rw [Op.graph_smul]; exact On.mono oT.1 (by sites)
  have z (b a) (h : p b a = 0) : perm g (Q b a) = ⊥ := by simp [eQ, h]
  refine ⟨Bool.rec ⟨_, 1, isUnit_one, oQ' false, Op.lies_iff.1 (lying _ _).one_mem⟩
    ⟨_, g • φ, unit.map (MulSemiringAction.toRingHom Laurent.Sym _ g), oQ' true, oφ⟩,
    fun a => (apart a).imp (z true a) (z false a), ?_⟩
  have k (b) : ((Q b).image (perm g)).mix X = perm g ((Q b).mix X) := by simp only [(Q b).map_mix, On.fixed (o _) fix]
  simp only [Mean.of, Op.turnEmb_apply, k, Op.graph_smul]
  rw [(Op.turn_eq_iff isUnit_one).2 fun _ => Iff.rfl, show turn (perm g φ.graph) (perm g ((Q true).mix X)) = perm g (Op.turnEmb unit ((Q true).mix X)) by simp [turn],
    Emb.dist_eq]
  let N (t : ι × ι) : L.Sub ι := (defect p φ fun a => A a t.1 t.2).ker.comap (.pull fun _ => t.2)
  have big (s : Finset (ι × ι)) : exc ⊤ (s.inf N) ≤ #s * δ := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons t s _ h =>
      have := excess_comap_le₄ (.pull fun _ => t.2) ⊤ (defect p φ fun a => A a t.1 t.2).ker
      rw [comap_top, excess_of_ge₂ (le_top (a := Op.ker _))] at this
      grw [inf_cons, excess_inf_le₂, h, this]; simp; linarith [near t]
  have same : Op.turnEmb unit ((Q true).mix X) ⊓ Op.turnEmb unit (univ.inf N) = (Q false).mix X ⊓ Op.turnEmb unit (univ.inf N) := by
    ext v; refine and_congr_left fun h => ?_
    obtain ⟨v, m, rfl⟩ := Op.mem_turn_graph.1 h
    simp only [mem_finsetInf, N, Lin.Sub.mem_comap, Op.mem_ker, defect, Op.sub_apply, Op.mul_apply, sub_eq_zero, Mat.pull_app, mem_univ, Prod.forall, true_imp_iff] at m
    refine (Op.apply_mem_turn unit).trans (Iff.trans ?_ (mem_group (X := (Q false).mix X)).symm)
    simp only [mix, Op.mem_null, ← m, ← map_sum, map_eq_zero_iff φ (Op.isUnit_iff_bijective.1 unit).1]
  have l (U V : L.Sub ι) : dist (U ⊓ Op.turnEmb unit V) U ≤ exc ⊤ V := by
    rw [dist_of_le inf_le_left, ← excess_eq_rank_sub_rank_inf₂, ← (Op.turnEmb unit).excess_hom_eq ⊤, Lax.map_top]; exact excess_mono₃ le_top le_rfl
  grw [dist_triangle_left _ _ (Op.turnEmb unit ((Q true).mix X) ⊓ Op.turnEmb unit (univ.inf N)), l, same, l, big, card_univ]; linarith

end SteinbergForms.Descent.Transport
