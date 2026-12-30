import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.SumToRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.MatchedPairSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Multiples

noncomputable section
namespace FormsAsCovers.Summit.Transport.Seeds
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Matrix RamanujanBound Grand.Variety
open GaussianFoundations.TestsBoundedBy (even odd halves)
open Tests.Filtration (of_add of_one of_mem exists_of value_of act_of)
open Grand.Limit (Divisors)
open Rate.Seed (dim dim_mono dim_map_le)
open Rate.Match (exists_into even_large exists_ev Sections Wild)
open Model.Over (mul IsMultiple Kernels)
open Model (Matrices)

variable {K : Type} [OpField K] {S : Set Site}

theorem even_or_odd (s : Site) : s ∈ Set.range even ∨ s ∈ Set.range odd := by
  obtain ⟨t | t, rfl⟩ := halves.surjective s; exacts [.inl ⟨t, rfl⟩, .inr ⟨t, rfl⟩]

theorem lies_of_commute {x : K} (c : S.Countable) (h : ∀ c : K, Lies Sᶜ c → Commute x (ev c)) : Lies (.range odd ∪ even '' S) x := by
  obtain ⟨A, cA, l⟩ := exists_lies x
  have cT : (A ∩ .range odd ∪ even '' S).Countable := (cA.mono Set.inter_subset_left).union (c.image _)
  obtain ⟨g, fix, sub⟩ := Grand.Transport.exists_perm_into cT cA fun k : (Set.range even \ A).Countable => even_large (k.of_sdiff cA)
  have image : g '' A ⊆ (A ∩ .range odd ∪ even '' S) ∪ .range even \ A := Set.image_subset_iff.2 fun s m =>
    (em _).imp (fun k => (fix s k).symm ▸ k) fun k => (sub ⟨s, ⟨m, k⟩, rfl⟩).1
  obtain ⟨θ, u, o, e⟩ := OpField.swaps g _ (fun _ => x) cT fix
  obtain ⟨k, fix', Y, oY, sub'⟩ := exists_into θ ((cA.union (cA.image g)).union cT) even_large
  have on : Lies (.range even \ even '' S) (k • θ) := ((oY.inter o).image k).mono ((sub' _).trans fun s => by have := even_or_odd s; have := @image s; grind only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff])
  obtain ⟨t, eq⟩ := exists_ev (on.mono Set.sdiff_subset)
  have off : Lies Sᶜ t := by
    obtain ⟨B, cB, oB⟩ := exists_lies t
    obtain ⟨p, e⟩ := Site.exists_extend (cB.union c) even.injective.injOn
    rw [← eq, show ev t = p • t from QuaternionForms.move_eq even (oB.mono Set.subset_union_left) e] at on
    refine (inv_smul_smul p t ▸ on.image p⁻¹).mono ?_
    rintro _ ⟨s, m, rfl⟩ n; exact m.2 ⟨_, n, (e _ (.inr n)).symm.trans (by simp)⟩
  have same := congrArg (k • ·) (e 0)
  simp only [smul_mul', l.fixed fun s m => fix' s (.inl (.inl m)), (l.image g).fixed fun s m => fix' s (.inl (.inr m))] at same
  replace same := (u.map (MulSemiringAction.toRingHom _ _ k)).mul_right_cancel ((eq ▸ h t off).trans same)
  have := (l.image g).mono image
  rw [← same] at this; exact (l.inter this).mono fun _ m => m.2.elim (Or.imp_left And.right) fun n => (n.2 m.1).elim

def room : Set Site := odd '' .range odd

theorem exists_vacate (K : Type) [OpField K] : ∃ φ : K →+* K, (∀ c, φ (ev c) = ev c) ∧ ∀ x, Lies roomᶜ (φ x) := by
  let μ : Site ↪ Site := halves.symm.toEmbedding.trans ((Function.Embedding.sumMap (.refl _) even).trans halves.toEmbedding)
  refine ⟨QuaternionForms.moveHom μ, fun c => (QuaternionForms.move_eq (g := 1) μ (lies_ev c) (by rintro _ ⟨s, rfl⟩; simp [μ, even])).trans (one_smul ..), fun x => (QuaternionForms.lies_move μ (Nominal.lies x)).mono ?_⟩
  rintro _ ⟨s, -, rfl⟩ ⟨_, ⟨t, rfl⟩, e⟩
  obtain ⟨s | s, rfl⟩ := halves.surjective s <;> simp [μ, odd, even] at e

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {n : Deg H → ℕ} {a b : Deg H}

variable (Y) in
abbrev Lim : Type := UltraPower Y.F late

def IsOdd (R : Matrices Y.all Y.C n) (a : Deg H) : Prop :=
  (∀ c, R.act a a (Y.const c) = ev (UltraPower.mk late c) • R.act a a 1) ∧ ∀ i j c, Commute (R.act a a 1 i j) (ev c)

theorem exists_moved (fin : ∀ a, elen (M.obj a) ≠ ⊤) : ∃ (n : Deg H → ℕ) (R : Matrices Y.all Y.C n), IsMultiple 1 M R.module ∧
    (∀ a b s i j, Lies roomᶜ (R.act a b s i j)) ∧ ∀ a, Model.Over.IsOver M a → IsOdd R a := by
  obtain ⟨⟨n, R, ι, h, e⟩, φ, fix, off⟩ := And.intro (Model.Over.exists_even fin) (exists_vacate Y.C)
  have (a : Deg H) : ∃ F, Model.Shows (ι a) F ∧ (Model.Over.IsOver M a → Lies (.range odd) F) := by
    by_cases o : Model.Over.IsOver M a
    · refine ((h.shows a).exists_odd ((UltraPower.mk_surjective late).forall.2 fun c v => ⟨_, (h.comm (Model.Over.const_mem_sub c a) v).symm.trans ?_⟩)).imp fun _ k => ⟨k.2, fun _ => k.1⟩
      rw [e a o, smul_mulVec, (h.shows a).fix]
    · exact ⟨_, h.shows a, (o · |>.elim)⟩
  choose F shows lies using this
  have left a : F a * R.act a a 1 = R.act a a 1 := ((h.shows a).ext (B := 1) (by simp [(shows a).fix])).trans (one_mul _)
  have right a : R.act a a 1 * F a = F a := ((shows a).ext (B := 1) (by simp [(h.shows a).fix])).trans (one_mul _)
  let Q : Matrices Y.all Y.C n := ⟨fun a b s => R.act a b s * F a, fun p q => by rw [R.add p q, Matrix.add_mul], fun {a b c s t} p q => by
    rw [← R.mul p q, ← R.one_mul p]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (F b), left]⟩
  have k : Q.IsMatrixModel M ι := ⟨fun a => by simpa only [Q, right] using shows a, fun m v => by rw [← h.comm m, ← mulVec_mulVec, (shows _).fix]⟩
  refine ⟨n, Q.map φ, fun _ _ _ _ a b x => ?_, fun _ _ _ _ _ => off _, fun a o => ⟨fun c => ?_, fun i j c => ?_⟩⟩
  · rw [k.rank, (Q.map (φ : Y.C →ₙ+* Y.C)).of_module.rank, one_mul]; exact Mx.rk_map (φ := φ) (by simp [norm_hom]) (Q.blocks a b x)
  · ext; simp only [Q, Matrices.map_act, e a o, Matrix.smul_mul]; exact (map_mul φ ..).trans (congrArg (· * _) (fix _))
  · simpa only [fix, Q, Matrices.map_act, right] using! ((((lies a o).apply i).apply j).apart (lies_ev c) disjoint_halves.symm).commute.map φ

variable {R : Matrices Y.all Y.C n}

theorem IsOdd.mul_const (o : IsOdd R a) {s} (m : s ∈ Y.all.sec ↑(b - a)) (c) : R.act a b (s * Y.const c) = MulOpposite.op (ev (UltraPower.mk late c)) • R.act a b s := by
  conv_rhs => rw [← R.mul_one m]
  rw [← R.mul (Model.Over.const_mem_sub c a) m, o.1]; ext; simp [mul_apply, Finset.sum_mul, mul_assoc, (o.2 ..).eq]

theorem IsOdd.lies (o : IsOdd R a) (o' : IsOdd R b) {s : Lim Y} (m : (fun _ => s) ∈ Y.all.sec ↑(b - a)) (l : Lies S s) (i j) :
    Lies (.range odd ∪ even '' S) (R.act a b (fun _ => s) i j) := by
  obtain ⟨T, sub, c, l⟩ := l.exists_countable
  refine (lies_of_commute c ((UltraPower.mk_surjective late).forall.2 fun f k => ?_)).mono (by gcongr)
  obtain ⟨g, e, k⟩ := k.exists_copy c (Nominal.lies f)
  have := o.mul_const m (g • f)
  rw [show (fun _ => s) * Y.const (g • f) = Y.const (g • f) * fun _ => s from
    funext fun n => (l.apart ((emb _ (Lim Y)).lies_iff.2 (k.apply n)) disjoint_compl_right).commute, ← R.mul m (Model.Over.const_mem_sub _ b), o'.1, Matrix.smul_mul, R.one_mul m] at this
  rw [← e, UltraPower.smul_mk]; exact (congrFun₂ this i j).symm

variable (Y) in
abbrev wild : Wild (Lim Y) Y.C := ⟨Y.Fn, (UltraPower.diag late).toRingHom, (emb Y.C Y.Fn).toRingHom⟩

variable (off : ∀ a b s i j, Lies roomᶜ (R.act a b s i j))

def scale (b : Deg H) : lying Y.C room →+* Module.End Y.Cᵐᵒᵖ (R.module.obj b) where
  toFun c := (left _ c.1).restrict <| by rintro _ ⟨v, rfl⟩; exact ⟨c.1 • v, mulVec_left (fun i j => (off b b 1 i j).apart c.2 disjoint_compl_left) v⟩
  map_one' := by ext : 2; exact one_smul Y.C _
  map_mul' _ _ := by ext : 2; exact mul_smul (α := Y.C) ..
  map_zero' := by ext : 2; exact zero_smul Y.C _
  map_add' _ _ := by ext : 2; exact add_smul (R := Y.C) ..

variable (a) (deg : Idx →+ Deg H) (pos : ∀ q, 0 ≤ (deg q).1) {top : Idx} (odd : ∀ q ≤ top, IsOdd R (a + deg q))

@[reducible] def family : Family (Lim Y) Y.C where
  sec δ := (Y.all.sec (deg δ)).comap (Pi.constAddMonoidHom ..)
  one_mem δ := Y.all.one (pos δ)
  mul_mem p q := sec_mul (Y := Y) q p (by rw [map_add, add_comm])
  T := .range TestsBoundedBy.odd \ room
  subset := Set.sdiff_subset
  n q := n (a + deg q)
  act q r s := if r ≤ top then R.act _ _ fun _ => s else 0
  add := by
    rintro q δ _ s t rfl u v
    split; exacts [R.add (sec_congr u (by simp)) (sec_congr v (by simp)), (add_zero 0).symm]
  mul := by
    rintro q δ _ ε _ s t rfl rfl u v
    by_cases l : q + δ + ε ≤ top
    · simp only [l, le_self_add.trans l, ite_true]; exact R.mul (sec_congr u (by simp)) (sec_congr v (by simp))
    · simp only [l, ite_false, Matrix.zero_mul]
  lies := by
    rintro q δ _ s S rfl u o i j
    split_ifs with l
    exacts [(((odd q (le_self_add.trans l)).lies (odd _ l) (sec_congr u (by simp)) o i j).inter (off ..)).mono (by grind), (lying _ _).zero_mem]

variable {a} {J k ρ : ℕ} {m ω η : ℝ} {q r : Idx}

theorem len_family (l : q ≤ top) : (family a off deg pos odd).len q = Model.dim R.module (a + deg q) := by
  rw [← Model.reach_one, R.of_module.reach (Y.all.one_mem_sub _)]; exact congrArg Mx.rk (ite_eq_left l)

theorem isThin_family (c : Grand.Limit.IsConvex (deg (0, 4, J)).1) (size : ∀ q ≤ top, Model.dim R.module (a + deg q) ≤ m)
    (thin : ∀ q δ, q + δ ≤ top → δ.1 = 0 → ∀ s ∈ Y.all.sec (deg δ), IsUnit s → Model.Over.loss R.module (a + deg q) (a + deg (q + δ)) s ≤ ω) :
    (family a off deg pos odd).IsThin (wild Y) top J m ω where
  size q l := (len_family off deg pos odd l).trans_le (size q l)
  near {q r} u v e := by
    obtain ⟨δ, rfl⟩ := exists_add_of_le u
    have := le_reach (thin q δ v (by simpa using e) 1 (Y.all.one (pos δ)) isUnit_one)
    rw [R.of_module.reach (sec_congr (Y.all.one (pos δ)) (by simp))] at this
    simp only [len_family off deg pos odd v, len_family off deg pos odd (u.trans v), v, ite_true]; exact ⟨this.1, this.2.1⟩
  steady {q} l κ _ s w mem u := by
    obtain ⟨w, rfl⟩ := (UltraPower.mk_surjective late).comp_left w
    have o := odd q (le_self_add.trans l)
    have p i : (fun _ => s i) ∈ Y.all.sec ↑(a + deg (q + (0, 4, J)) - (a + deg q)) := sec_congr (mem i) (by rw [map_add]; abel)
    have t i := Y.all.mul_mem_sub (Model.Over.const_mem_sub (w i) _) (p i)
    have := Kernels.le (r := ω) (fun s m u => by simpa only [map_add, add_assoc] using (le_reach (thin q _ l rfl s m u)).1) (Model.Over.isOver_module o.1) c
      (sec_congr (sum_mem (t := .univ) fun i _ => t i) (by rw [map_add]; abel))
    rw [isUnit_iff_rank.1 (by simpa only [map_sum, map_mul, Model.Over.fn_const] using! u), mul_one, add_assoc, ← map_add, R.of_module.reach (sum_mem fun i _ => t i)] at this
    have e := map_sum (AddMonoidHom.mk' (fun s : Y.all.sec _ => R.act _ _ s.1) fun s t => R.add s.2 t.2) (fun i => ⟨_, t i⟩) .univ
    simp only [AddMonoidHom.mk'_apply, AddSubgroup.val_finsetSum, o.mul_const (p _)] at e
    simpa only [len_family off deg pos odd (le_self_add.trans l), l, ite_true, e] using! this

set_option backward.isDefEq.respectTransparency false in
theorem pairs_of_level {ξ : Lim Y} {z : (Fin ρ → ℕ) → Lim Y} {N} (L : (family a off deg pos odd).Level ξ z room N k J q r η) (u : q ≤ top) (v : r ≤ top)
    (mem : ∀ s ∈ N, ∀ l ≤ J, ∀ e, q.1 + ∑ v, e v = r.1 → (fun _ => s * ξ ^ l * z e) ∈ Y.all.sec ↑(a + deg r - (a + deg q))) {S : Set Y.Ring}
    (sub : ∀ t ∈ S, ∃ s ∈ N, ∃ c e, q.1 + ∑ v, e v = r.1 ∧ ∀ l : ℕ, t * (fun _ => ξ) ^ l = (fun _ => s * ξ ^ l * z e) * Y.const c) :
    ∃ p : Pairs R.module (a + deg q) k, p.Fills η ∧ defect (p.span (fun _ => ξ) J S (a + deg r)) ≤ η := by
  obtain ⟨Λ, lies, Z, A, onto, graph, into⟩ := L
  simp only [len_family off deg pos odd u, u, v, ite_true] at onto into
  refine ⟨⟨fun c => GrMod.homMk (fun b => ModuleCat.ofHom (scale off b ⟨_, lies c⟩)) fun b b' x m => ?_, Λ.T, Λ.disjoint, Λ.subset, fun c b => ?_,
    Z.map ((Mx.lin (R.act _ _ 1)).rangeRestrict.compLeft Bool)⟩, fun c => (onto c).trans (add_le_add ?_ le_rfl), le_trans ?_ graph⟩
  · rw [GrMod.mk'_act m]; ext v : 3; exact mulVec_left (fun i j => ((off b b' _ i j).apart (lies c) disjoint_compl_left)) v.1 |>.symm
  · have : (roots (Λ.T c)).aeval (⟨_, lies c⟩ : lying Y.C room) = 0 := Subtype.ext ((map_roots (lying Y.C room).subtype ..).symm.trans (Λ.root c))
    exact (map_roots (scale off b) ..).trans (by rw [this, map_zero])
  · refine le_trans (dim_mono ?_ le_rfl) (dim_map_le (f := Submodule.subtype _) bot_le _)
    rintro _ ⟨v, m, rfl⟩; exact ⟨_, ⟨_, ⟨v, m, rfl⟩, rfl⟩, rfl⟩
  change dim _ ⊥ ≤ dim _ ⊥
  rw [← LinearMap.ker_eq_bot (f := (Mx.img (R.act _ _ 1)).subtype.compLeft Bool) |>.2 Subtype.val_injective.comp_left, ← Submodule.comap_bot (LinearMap.compLeft ..),
    ← Rate.Seed.dim_map]
  refine dim_mono (Submodule.map_le_iff_le_comap.2 ?_) le_rfl
  rw [Submodule.comap_inf]
  refine inf_le_inf (Pairs.span_le.2 ?_) fun v e => congrArg Subtype.val (e : v true = 0)
  rintro t m l le _ ⟨v, h, rfl⟩
  obtain ⟨s, n, c, e, sum, eq⟩ := sub t m
  refine Eq.subst (motive := (· ∈ A)) (funext fun i => ?_) (into s n l le e sum (UltraPower.mk late c) v h)
  have p := Y.all.mul_mem_sub (Model.Over.const_mem_sub c _) (mem s n l le e sum)
  change _ = ((scale off _ ⟨_, lies i⟩ ^ l) (mul R.module _ _ _ _)).1
  rw [← map_pow, eq, mul, GrMod.mk'_act (of_mem ..)]
  change _ = Λ.Λ i ^ l • (R.act _ _ (Y.all.value _) *ᵥ R.act _ _ 1 *ᵥ v i)
  rw [value_of p, mulVec_mulVec, R.mul_one p, (odd q u).mul_const (mem s n l le e sum)]
  congr 1; ext; simp [mulVec, dotProduct, mul_assoc]

end FormsAsCovers.Summit.Transport.Seeds
