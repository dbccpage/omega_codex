import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.JetAction
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.WidthTransfer
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory MulOpposite

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

namespace Label.Source

variable {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] {L : Label K P Γ H}
  {j j' j'' : Cocycle σ P Γ} {T : L.Source j} {T' : L.Source j'} {T'' : L.Source j''} {Φ Ψ : L.End} {m n : Bop K} {s : L.Fun}

theorem proj_mul_eq_zero (T : L.Source j) (h : ∀ z, T.sec z * m = 0) : T.proj * m = 0 :=
  (T.code.map_smul (op m) _).symm.trans ((congrArg _ (Jets.Fun.ext (s' := 0) h)).trans (map_zero _))

structure Gives (T : L.Source j) (T' : L.Source j') (Φ : L.End) (m : Bop K) : Prop where
  mem : Φ T.sec ∈ L.sections j'
  code_eq : T'.code (Φ T.sec) = m * T.proj

namespace Gives

theorem of_mem (h : Φ T.sec ∈ L.sections j') : T.Gives T' Φ (T'.code (Φ T.sec)) := ⟨h, T.code_map T' Φ T.sec_mem⟩

theorem of_eq (h : Φ T.sec = T.sec) : T.Gives T Φ 1 := ⟨h.symm ▸ T.sec_mem, by rw [h, one_mul, proj]⟩

variable (h : T.Gives T' Φ m)
include h

theorem comp (k : T'.Gives T'' Ψ n) : T.Gives T'' (Ψ * Φ) (n * m) :=
  ⟨T'.map_mem (Φ := Ψ) k.1 h.1, by rw [Module.End.mul_apply, T'.code_map T'' Ψ h.1, k.2, mul_assoc, T'.proj_mul_code h.1, h.2, mul_assoc]⟩

theorem sub (k : T.Gives T' Ψ n) : T.Gives T' (Φ - Ψ) (m - n) := ⟨sub_mem h.1 k.1, by simp [h.2, k.2, sub_mul]⟩

theorem apply_eq {x} (k : x ∈ T.space) : Bop.val (T'.code (Φ T.sec)) x = Bop.val m x := by
  obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 k
  have e : T'.code (Φ T.sec) * T.proj = m * T.proj := by simp [h.2, mul_assoc]
  simpa using congr(Bop.val $e y)

theorem preimage (B) : T.space ⊓ (Bop.val m).preimage (T'.sub B) = T.sub (B.comap Φ) := by
  rw [T.sub_comap T' h.1]; ext; simp +contextual [h.apply_eq]

theorem image_le {A B : L.Sub} (l : ∀ s ∈ L.sections j, s ∈ A → Φ s ∈ B) : (Bop.val m).image (T.sub A) ≤ T'.sub B := by
  rw [Lin.Map.image_le_iff, ← T.sub_sections_inf]
  exact (T.sub_mono (A := L.sections j ⊓ A) (B := B.comap Φ) fun s m => l s m.1 m.2).trans ((h.preimage B).ge.trans inf_le_right)

theorem image_space_le {B : L.Sub} (l : Φ T.sec ∈ B) : (Bop.val m).image T.space ≤ T'.sub B := T.sub_top ▸ h.image_le fun _ m _ => T.map_mem l m

theorem image_sub (k : T.Gives T' Ψ n) (e : Φ = Ψ) : (Bop.val (m - n)).image T.space ≤ ⊥ := T'.sub_bot ▸ (h.sub k).image_space_le (by simp [e])

theorem sec_apply (z) : Φ T.sec z = T'.sec z * T'.code (Φ T.sec) := (DFunLike.congr_fun (T'.code_smul_sec h.1) z).symm

end Gives
end Label.Source

def Terms.Takes (Q : Terms σ (Fin 2 → Hs) (Fin 2 → G)) (v v' w w' : ℝ) : Prop := v ≤ w ∧ v' ≤ w' ∧ Q.In (canonical₂ (w - v) (w' - v'))

variable (K) in
structure Ladder (Y : Set G) (W : Set ℝ) where
  label : Fin 2 → Label K Hs Γ G
  sites : Fin 2 → Set Site
  source (a) (w : W) : (label a).Source (canonical w)
  pos (w : W) : 0 < w.1
  lower (a) : (label a).Lower
  window (a) : Y ⊆ (label a).window
  countable (a) : (sites a).Countable
  disjoint : Pairwise fun a b => Disjoint (sites a) (sites b)
  subset (a w) : (source a w).sites ⊆ sites a
  allSites_subset (a) : (label a).allSites ⊆ sites a

theorem Label.nonempty_ladder (L : Label K Hs Γ G) (h : L.Lower) {W : Set ℝ} (f : W.Finite) (p : ∀ w ∈ W, 0 < w) : Nonempty (Ladder K L.window W) := by
  have := f.to_subtype
  choose C q d using fun w : W => L.exists_dim_shrink_le (canonical w)
  obtain ⟨c, o, l⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun w => eventually_ge_atTop (C w))).exists
  obtain ⟨e, r, -⟩ := L.exists_part (c := c⁻¹) (by positivity) (inv_le_one_of_one_le₀ o) Set.countable_empty
  choose T _ using fun w : W => (L.shrink e).exists_source (canonical w)
    ((d w e).trans (ENNReal.ofReal_le_one.2 (r ▸ mul_inv_le_one_of_le₀ (l w) (by positivity)))) Set.countable_empty
  have k := (L.shrink e).countable_allSites.union (Set.countable_iUnion fun w => (T w).countable)
  obtain ⟨g, n⟩ := Site.exists_disjoint k k
  refine ⟨fun a => (L.shrink e).copy (![1, g] a), fun a => ![1, g] a '' _, fun a w => (T w).copy _, fun w => p w w.2, fun _ => h, fun _ => le_rfl,
    fun _ => k.image _, ?_, fun a w => Set.image_mono fun _ m => .inr (Set.mem_iUnion.2 ⟨w, m⟩),
    fun a => (allSites_copy ..).trans_le (Set.image_mono Set.subset_union_left)⟩
  generalize ((L.shrink e).allSites ∪ ⋃ w, (T w).sites) = S at n
  simp [Pairwise, n, n.symm]

namespace Ladder

open Label.Source

variable {Y : Set G} {W : Set ℝ} (T : Ladder K Y W) {Q : Terms σ Hs G} {Λ : Terms σ (Fin 2 → Hs) (Fin 2 → G)} {u v w v' w' : W}

theorem disjoint_sites : Disjoint (T.sites 0) (T.sites 1) := T.disjoint (by simp)

theorem apart : Apart T.label := fun _ _ n => (T.disjoint n).mono (T.allSites_subset _) (T.allSites_subset _)

abbrev square := Label.pi T.label T.apart

def framing (a : Fin 2) (w : W) : Framing K := ⟨T.label a, w, T.pos w, T.source a w⟩

abbrev frame (a : Fin 2) (w : W) := (T.framing a w).frame

def framings (v w : W) : DisjointFramings K (Fin 2) := ⟨fun a => T.framing a (![v, w] a), fun _ _ n => (T.disjoint n).mono (T.subset _ _) (T.subset _ _)⟩

def pair (v w : W) : T.square.Source (.pi fun a => canonical (![v, w] a).1) := .pi (fun a => T.source a (![v, w] a)) (T.framings v w).disjoint

theorem on_sec (a w z) : ((T.source a w).sec z).On (T.sites a) := ((T.source a w).on_sec z).mono (T.subset a w)

theorem on_proj (a w) : (T.source a w).proj.On (T.sites a) := (T.source a w).on_proj.mono (T.subset a w)

theorem pair_sec (z) : (T.pair v w).sec z = (T.source 0 v).sec (z 0) * (T.source 1 w).sec (z 1) :=
  (T.apart.tensor_apply (separate (fun a => T.source a (![v, w] a)) (T.framings v w).disjoint) z).trans (Bop.prod_two T.disjoint fun _ => T.on_sec _ _ _)

theorem pair_proj : (T.pair v w).proj = (T.source 0 v).proj * (T.source 1 w).proj :=
  (proj_pi (fun a => T.source a (![v, w] a)) _).trans (Bop.prod_two T.disjoint fun _ => T.on_proj _ _)

theorem pair_space : (T.pair v w).space = (T.frame 0 v).space ⊓ (T.frame 1 w).space :=
  (T.framings v w).space_eq.trans (eq_of_forall_le_iff fun _ => le_iInf_iff.trans (Fin.forall_fin_two.trans le_inf_iff.symm))

def map (Q : Terms σ Hs G) (v w : W) : Bop K := (T.source 0 w).code (Q.op _ (T.source 0 v).sec)

def form (Λ : Terms σ (Fin 2 → Hs) (Fin 2 → G)) (v v' w w' : W) : Bop K := (T.pair w w').code (Λ.op _ (T.pair v v').sec)

theorem on_map (Q v w) : (T.map Q v w).On (T.sites 0) := on_code _ (T.subset 0 w) fun z => by
  rw [Q.op_apply (T.lower 0)]; exact ((Q.on_value _ z).mono (T.allSites_subset 0)).mul (T.on_sec _ _ _)

theorem iUnion_sites : ⋃ a, T.sites a = T.sites 0 ∪ T.sites 1 := by ext; simp

theorem on_value (Λ : Terms σ _ _) (z) : (Λ.value T.square.toCuts z).On (T.sites 0 ∪ T.sites 1) :=
  (Λ.on_value _ z).mono (by rw [T.apart.allSites_pi, ← iUnion_sites]; exact Set.iUnion_mono T.allSites_subset)

theorem lower_square : T.square.Lower := .pi T.lower T.apart.charts

theorem on_form (Λ v v' w w') : (T.form Λ v v' w w').On (T.sites 0 ∪ T.sites 1) :=
  have l (v w) : (T.pair v w).sites ⊆ T.sites 0 ∪ T.sites 1 := T.iUnion_sites ▸ Set.iUnion_mono fun _ => T.subset _ _
  on_code _ (l _ _) fun z => by rw [Λ.op_apply T.lower_square]; exact (T.on_value Λ z).mul (((T.pair v v').on_sec z).mono (l _ _))

theorem gives_map (h : Q.HasWidth (w - v)) : (T.source 0 v).Gives (T.source 0 w) (Q.op _) (T.map Q v w) :=
  .of_mem (h.op_mem (sec_mem _) (T.pos v).le (by simp))

theorem gives_form (h : Λ.Takes v v' w w') : (T.pair v v').Gives (T.pair w w') (Λ.op _) (T.form Λ v v' w w') := by
  have e {v w : W} (l : v.1 ≤ w) : (canonical (σ := σ) w).Same (canonical (w - v) * canonical v) := by
    simpa using canonical_add (σ := σ) (sub_nonneg.2 l) (T.pos v).le
  refine .of_mem (h.2.2.op_mem ?_ (sec_mem _))
  rw [canonical₂, ← Cocycle.pi_mul]; exact .pi (Fin.forall_fin_two.2 ⟨e h.1, e h.2.1⟩)

theorem gives_eval (h : Q.HasWidth (w - v)) (u) : (T.pair v u).Gives (T.pair w u) ((Q.eval 0).op _) (T.map Q v w) := by
  have g := T.gives_map h
  have c {x : Bop K} (o : x.On (T.sites 1)) := ((T.on_map Q v w).commute o T.disjoint_sites).eq
  have e : (Q.eval 0).op _ (T.pair v u).sec = op (T.map Q v w) • (T.pair w u).sec := Jets.Fun.ext fun z => by
    rw [Terms.eval_op_apply T.apart Q (T.lower 0) (Label.mem_sections.1 (T.pair v u).sec_mem).1, pair_sec, ← mul_assoc, ← Q.op_apply (T.lower 0),
      g.sec_apply, ← map, Jets.smul_apply, pair_sec, mul_assoc, c (T.on_sec _ _ _), unop_op, mul_assoc]
  refine ⟨e ▸ Submodule.smul_mem _ _ (sec_mem _), ?_⟩
  rw [e, map_smul, op_smul_eq_mul, ← proj, pair_proj, pair_proj, mul_assoc, ← c (T.on_proj _ _), ← mul_assoc, ← mul_assoc, ← g.2, map, proj_mul_code _ g.1]

theorem space_le_iSup {ι : Type} {Q : ι → Terms σ Hs G} (h : ∀ b, (Q b).HasWidth (w - v))
    (l : (T.label 0).sections (canonical w) ≤ ⨆ b, ((T.label 0).sections (canonical v)).map ((Q b).op _)) :
    (T.frame 0 w).space ≤ ⨆ b, (Bop.val (T.map (Q b) v w)).image (T.frame 0 v).space := by
  have k := (T.source 0 w).sub_mono l
  rw [sub_iSup _ fun b => Submodule.map_le_iff_le_comap.2 fun _ => map_mem _ (T.gives_map (h b)).1] at k
  simp only [sub_map _ _ (T.gives_map (h _)).1 le_rfl, sub_sections] at k
  exact k

theorem form_comm (b : Λ.OnBoxes) (h : Λ.Takes u v' v w') (k : Λ.Takes v v' w w') {g : Equiv.Perm Site} (e : ∀ s ∈ T.sites 0, g s = s)
    (n : Disjoint (T.sites 1) (g '' T.sites 1)) : g • T.form Λ v v' w w' * T.form Λ u v' v w' = T.form Λ v v' w w' * g • T.form Λ u v' v w' := by
  have step {u v : W} (h : Λ.Takes u v' v w') {g : Equiv.Perm Site} (e : ∀ s ∈ T.sites 0, g s = s) (z y) :
      (T.source 0 v).sec z * g • (T.source 1 w').sec y * g • T.form Λ u v' v w' =
        g • Λ.value T.square.toCuts ![z, y] * ((T.source 0 u).sec z * g • (T.source 1 v').sec y) := by
    have := congr(g • $((T.gives_form h).sec_apply ![z, y]))
    simp only [Λ.op_apply T.lower_square, pair_sec, smul_mul', (T.on_sec _ _ _).fixed e] at this
    exact this.symm
  have fix {u v : W} (h : Λ.Takes u v' v w') :
      (T.source 0 v).proj * T.form Λ u v' v w' = T.form Λ u v' v w' ∧ (T.source 1 w').proj * T.form Λ u v' v w' = T.form Λ u v' v w' := by
    rw [form, ← proj_mul_code _ (T.gives_form h).1, pair_proj]
    refine ⟨by simp [← mul_assoc], ?_⟩
    rw [((T.on_proj 0 v).commute (T.on_proj 1 w') T.disjoint_sites).eq]; simp [← mul_assoc]
  have root {g : Equiv.Perm Site} (e : ∀ s ∈ T.sites 0, g s = s) {x y : Bop K} (a : x.On (T.sites 1)) (b : y.On (T.sites 0)) : Commute (g • x) y := by
    rw [← b.fixed e, commute_iff_eq, ← smul_mul', ← smul_mul', b.commute a T.disjoint_sites]
  have half {g g' : Equiv.Perm Site} (e : ∀ s ∈ T.sites 0, g s = s) (e' : ∀ s ∈ T.sites 0, g' s = s) (n : Disjoint (g '' T.sites 1) (g' '' T.sites 1)) :
      let X := g' • T.form Λ v v' w w' * g • T.form Λ u v' v w'
      ((T.source 0 w).proj * X = X ∧ g • (T.source 1 w').proj * X = X ∧ g' • (T.source 1 w').proj * X = X) ∧ ∀ z y y',
        g • (T.source 1 w').sec y * (g' • (T.source 1 w').sec y' * ((T.source 0 w).sec z * X)) = g' • Λ.value T.square.toCuts ![z, y'] *
          (g • Λ.value T.square.toCuts ![z, y] * ((T.source 0 u).sec z * (g' • (T.source 1 v').sec y' * g • (T.source 1 v').sec y))) := by
    have leaf {g g' : Equiv.Perm Site} (e : ∀ s ∈ T.sites 0, g s = s) (e' : ∀ s ∈ T.sites 0, g' s = s) (n : Disjoint (g '' T.sites 1) (g' '' T.sites 1))
        {x y : Bop K} (a : x.On (T.sites 1)) (b : y.On (T.sites 0 ∪ T.sites 1)) : Commute (g • x) (g' • y) := (a.perm g).commute (b.perm g') (by
      rw [Set.image_union, Set.image_congr e', ← Set.image_congr e]
      exact ((Set.disjoint_image_iff g.injective).2 T.disjoint_sites.symm).union_right n)
    dsimp only
    refine ⟨⟨?_, ?_, ?_⟩, fun z y y' => ?_⟩
    · rw [← mul_assoc, ← (T.on_proj 0 w).fixed e', ← smul_mul', (fix k).1]
    · rw [(leaf e e' n (T.on_proj _ _) (T.on_form _ _ _ _ _)).left_comm, ← smul_mul', (fix h).2]
    · rw [← mul_assoc, ← smul_mul', (fix k).2]
    rw [(root e' (T.on_sec _ _ _) (T.on_sec _ _ _)).left_comm, ← mul_assoc ((T.source 0 w).sec z), ← mul_assoc (_ * _), step k e']
    simp only [mul_assoc]
    rw [(leaf e e' n (T.on_sec _ _ _) (T.on_value _ _)).left_comm, ← (root e' (T.on_sec _ _ _) (T.on_sec _ v _)).left_comm,
      (((T.on_sec 1 w' y).perm g).commute ((T.on_sec 1 v' y').perm g') n).left_comm, (root e (T.on_sec _ _ _) (T.on_sec _ v _)).left_comm,
      ← mul_assoc ((T.source 0 v).sec z), step h e, (leaf e' e n.symm (T.on_sec _ _ _) (T.on_value _ _)).left_comm,
      (root e' (T.on_sec _ _ _) (T.on_sec _ u _)).left_comm]
  obtain ⟨a, c⟩ := half (g := 1) (fun _ _ => rfl) e (by simpa)
  obtain ⟨a', c'⟩ := half (g' := 1) e (fun _ _ => rfl) (by simpa using n.symm)
  simp only [one_smul] at a a' c c'
  generalize g • T.form Λ v v' w w' * T.form Λ u v' v w' = X at *
  generalize T.form Λ v v' w w' * g • T.form Λ u v' v w' = X' at *
  have o {x y : Bop K} (a : x.On (T.sites 1)) (b : y.On (T.sites 1)) := a.commute (b.perm g) n
  suffices (T.source 0 w).proj * (g • (T.source 1 w').proj * ((T.source 1 w').proj * (X - X'))) = 0 by simpa only [mul_sub, a, a', sub_eq_zero]
  refine proj_mul_eq_zero _ fun z => ?_
  rw [← (root e (T.on_proj _ _) (T.on_sec _ _ _)).left_comm]; nth_rw 1 [proj, ← code_copy]
  refine proj_mul_eq_zero ((T.source 1 w').copy g) fun y' => ?_
  change g • (T.source 1 w').sec y' * _ = 0
  rw [((T.on_sec 0 w z).commute (T.on_proj 1 w') T.disjoint_sites).left_comm, ← (o (T.on_proj _ _) (T.on_sec _ _ _)).left_comm]
  refine proj_mul_eq_zero _ fun y => ?_
  rw [mul_sub, mul_sub, mul_sub, c, (o (T.on_sec _ _ _) (T.on_sec _ _ _)).left_comm, c', (o (T.on_sec _ _ _) (T.on_sec _ _ _)).eq, sub_eq_zero]
  exact (Terms.commute_value T.apart b T.lower (fun s m => e s (T.allSites_subset 0 m))
    (n.mono (T.allSites_subset 1) (Set.image_mono (T.allSites_subset 1))) _ _).symm.left_comm _

end Ladder

end SteinbergRankThree.Lam
