import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.BundleCombinations
import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.Main
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.ValuedFields.Adic

noncomputable section

namespace SteinbergForms.Lifting.Field
open Finset GaussianFoundations GaussianFoundations.Galois Maass SteinbergForms.Cycle MeasureTheory Factors Filter RankTwoForms ValuedField
open scoped Classical

variable {Ω k K K' : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P I κ : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {U V W W' Z : Set Site}
  {v v' s x y big : ℝ} {n : ℕ} [NeZero n] [Tensor K] [ValuedField K] [Tensor K'] [Countable I] {𝒰 : Ultrafilter I} {R : Factors n K κ} {w : κ → ℝ} {j : PartialFieldEmb F.const K}

theorem exists_transport [ValuedField K'] {σ : SitedFieldEmbedding K K'} (h : IsScalingEmbedding σ 1) (e : Site ↪ Site) :
    ∃ τ : Transport K K', τ.site = e ∧ ∀ X : K.Sub Unit, τ.emb X = σ (TestsBoundedBy.move e X) := by
  obtain ⟨f, k⟩ : ∃ f : IntegralOperators K → IntegralOperators K', ∀ a, IntegralOperators.val (f a) = σ.onMap (IntegralOperators.val a) :=
    ⟨fun a => .mk (σ.onMap (IntegralOperators.val a)) (by simpa using! Absolute.Valued.divisible_map h (t := 0) a.lattice_le), fun _ => rfl⟩
  refine ⟨⟨σ.toEmb.comp (TestsBoundedBy.move e), e, .comp (.mk' ⟨⟨f, IntegralOperators.ext (by simp [k])⟩, fun _ _ => IntegralOperators.ext (by simp only [k, map_mul]; exact Hom.onMap_comp ..)⟩
    fun _ _ => IntegralOperators.ext (by simp [k])) (IntegralOperators.move e), fun a => (k _).trans (Lin.Map.graph_injective ?_), fun o => σ.on (SteinbergRankThree.Bundles.DeFinettiTheory.on_move_image e o), fun t => ?_⟩,
      rfl, fun _ => rfl⟩
  · simp only [← Hom.map_graph, IntegralOperators.graph_move]; rfl
  change (IntegralOperators.val (f (IntegralOperators.move e _))).act _ = _
  rw [IntegralOperators.move_power, k, act_eq_relImage, ← Hom.map_graph, ← zero_div 1, ← h.mod_ball, ← h.mod_sub, ← Hom.map_relImage, ← act_eq_relImage]
  simp [IntegralOperators.lattice, IntegralOperators.power, h.mod_ball]

theorem exists_legs [Tensor k] [Complete k] [IsRich k] [ValuedField K'] [Countable κ] [GaussianFoundations.Unbounded (𝒰 : Filter I)] {σ : ℕ → SitedFieldEmbedding K K'} (h : ∀ r, IsScalingEmbedding (σ r) 1)
    {c : SitedFieldEmbedding k K'} (flat : ValuedFlat c ⊤) (triv : IsTrivialValuationOn c) (reg : R.Regular (𝒰 : Filter I) w) (pos : ∀ c, 0 < w c) (count : V.Countable) (plain : R.Plain V) :
    ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (e : SitedFieldEmbedding K' N) (Z : Set Site), Absolute (e.comp c) ∧ Z.Countable ∧ Disjoint Z V ∧
      ∀ r j', Cyc.Agrees j (e.comp (σ r)) j' → Nonempty (Leg 𝒰 R w j Z j') := by
  have b := Set.countable_iUnion fun c => (R.get c).countable
  obtain ⟨ν, inj, new⟩ := Site.exists_new (ℕ × ℕ) count
  obtain ⟨Z, z, off, le, mem⟩ : ∃ Z : Set Site, Z.Countable ∧ Disjoint Z V ∧ (∀ c, (R.get c).sites ⊆ Z) ∧ ∀ p, ν p ∈ Z := ⟨_, b.union (Set.countable_range ν),
    .union_left (Set.disjoint_iUnion_right.2 plain).symm (Set.disjoint_left.2 (Set.forall_mem_range.2 new)), fun c _ m => .inl (Set.mem_iUnion_of_mem c m), by simp⟩
  obtain ⟨code, one⟩ := Set.countable_iff_exists_injOn.1 z
  choose τ site emb using fun r => exists_transport (h r) ⟨fun s => if s ∈ Z then ν (r, code s) else s, fun s t => by
    have := @one s; have := @inj (r, code s) (r, code t); grind⟩
  replace site r s : (τ r).site s = if s ∈ Z then ν (r, code s) else s := congr($(site r) s)
  have apart {r r'} (n : r ≠ r') c : Disjoint (Set.range (τ r).site) ((τ r').site '' (R.get c).sites) := Set.disjoint_left.2 fun _ ⟨s, e⟩ ⟨t, m, d⟩ => by
    have := le c m; have := @inj (r, code s) (r', code t); rw [site] at e d; grind
  let R' : Factors n K' (ℕ × κ) := ⟨fun p => (R.get p.2).map (τ p.1), fun ⟨r, c⟩ ⟨r', d⟩ n => by
    obtain rfl | z := eq_or_ne r r'
    exacts [Set.disjoint_image_of_injective (τ r).site.injective (R.disjoint (by simpa using n)), (apart z d).mono_left (Set.image_subset_range ..)], R.rat.map (τ 0).hom.comp⟩
  obtain ⟨L⟩ := nonempty_lift (R := R') (w := (w ·.2)) (𝒰 := 𝒰) flat triv ⟨fun _ => (reg.nonempty _).image _, fun c => by simpa using! (reg.has c.2).map (τ c.1)⟩
    fun _ => pos _
  refine ⟨L.F, inferInstance, inferInstance, inferInstance, L.emb.comp (udiag 𝒰 K'), Z, L.absolute, z, off, fun r j' agrees => ?_⟩
  have test {S P x} (h : R.Test (𝒰 : Filter I) w S P x) := h.map (R' := R') (w' := (w ·.2)) (τ r) (Prod.mk_right_injective r) (fun _ => rfl) (fun _ => rfl)
    fun p n => apart (r' := p.1) (fun e => n ⟨p.2, Prod.ext e rfl⟩) p.2
  refine ⟨⟨fun X => L.Φ fun i d => (τ r).emb (X i (d ∘ Prod.map (r, ·) id)), fun h => L.rk_eq (test h), fun ⟨_, a⟩ ⟨_, b⟩ ⟨_, c⟩ ⟨_, d⟩ => ?_⟩, (τ r).site,
    fun s n => by simp [site, n], fun ⟨_, h⟩ => L.lies (test h), L.emb.comp (.uprod 𝒰 fun _ => σ r), fun c => by simpa using agrees c, fun {X} o => ?_⟩
  · have c := test c; have d := test d
    simp only [Pi.inf_apply, Pi.sup_apply, Hom.map_inf, Hom.map_sup] at c d ⊢
    exact L.pair (test a) (test b) c d
  have e i : (τ r).emb (X i) = σ r (X i) := by rw [emb, TestsBoundedBy.move_eq (g := 1) (o i), perm_one]; exact fun _ n => (ite_eq_right n).symm
  simp only [e]
  refine (L.const fun i => ?_).trans (by simp)
  refine σ r |>.on (On.mono (o i) (Set.compl_subset_compl.2 (Set.iUnion_subset fun p _ ⟨s, m, e⟩ => ?_)))
  simp [← e, site, le _ m, mem]

variable (F) in
def wide (w : ℝ) : Filter (Tuple Ω G P Unit) where
  sets := {p | ∃ U : Set Site, U.Countable ∧ ∀ M : Tuple Ω G P Unit, Cyc.Wide F (M.frame ()) (max 1 w) U → M ∈ p}
  univ_sets := ⟨∅, by simp, by simp⟩
  sets_of_superset := fun ⟨U, c, h⟩ l => ⟨U, c, fun M m => l (h M m)⟩
  inter_sets := fun ⟨_, c, h⟩ ⟨_, d, k⟩ => ⟨_, c.union d, fun M m => ⟨h M ⟨m.mem, m.le, m.off.mono_left le_sup_left⟩, k M ⟨m.mem, m.le, m.off.mono_left le_sup_right⟩⟩⟩

theorem eventually_wide (w) (c : U.Countable) (l : w ≤ max 1 big := by simp) : ∀ᶠ M in wide F big, Cyc.Wide F (M.frame ()) w U :=
  ⟨U, c, fun _ m => ⟨m.mem, (l.trans <| m.le ·), m.off⟩⟩

theorem eventually_off (c : U.Countable) : ∀ᶠ M in wide F big, Disjoint U M.sites := (eventually_wide 1 c).mono fun M h => sites_unit M ▸ h.off

theorem eventually_root {N : Lin} (y : Cyc N F) (f : S.Fits y.frame y.cell) (c : U.Countable) : ∀ᶠ M in wide F (max big ‖y.frame.width‖), Cyc.Root F (M.frame ()) y.cell U :=
  (eventually_wide ‖y.frame.width‖ c).mono fun _ m =>
    ⟨m.mem, ⟨F.subset m.mem, f.small, f.wide.trans fun a => ((le_abs_self _).trans (norm_le_pi_norm y.frame.width a)).trans (m.le a)⟩, m.off⟩

variable (S) in
def partSize (v : ℝ) (L : ℕ) : ℝ := reach G Unit (max (max (max (max 1 1) 1) (pathSize G Unit v (L + 1))) S.bound)

theorem eventually_plain [Countable κ] : ∀ᶠ M in wide F big, R.Plain M.sites :=
  (eventually_off (Set.countable_iUnion fun c => (R.get c).countable)).mono fun _ d => Set.disjoint_iUnion_right.1 d.symm

namespace Arm
variable {a b : Arm Ω G P (I → Family K κ)} (e : G → ℝ)

def coef (a : Arm Ω G P (I → Family K κ)) (i : Fin (2 * G.m + 1)) : ℝ := (-1) ^ i.1 * (a.last.frame ()).unit

variable (𝒰 R w j a b)

abbrev PairsTo (big : ℝ) : ℝ → Prop := Extrapolates F e big (Pairs 𝒰 R w j a b)

abbrev MeetsTo (big : ℝ) (y : Cyc (FieldUltrapower 𝒰 K) F) (X : I → K.Sub Unit) : ℝ → Prop := Extrapolates F e (max big ‖y.frame.width‖) fun M g x =>
  Meets 𝒰 R w j a M (fun _ => j y.frame.space) (fun i => ((y.at' (X i)).term j).null j ((M.frame ()).translate g⁻¹)) (y.frame.unit * x)

variable {𝒰 R w j a b e} [Complete K'] [IsRich K'] [IsRich Ω] [S.Smooth] [Countable κ] {j' : PartialFieldEmb F.const K'} (h : a.Sound 𝒰 R w j U v)
  (r : R.Regular (𝒰 : Filter I) w) (L : Leg 𝒰 R w j Z j') (z : Disjoint Z a.sites) (long : 2 * G.m < a.path.length) (O : F.Over j') {B B' : _ → Cyc K' F}

omit [Countable I] [Complete K'] [IsRich K'] [IsRich Ω] [S.Smooth] [Countable κ] in
theorem _root_.SteinbergForms.Lifting.Field.Leg.image_eq (d : Disjoint Z V) : L.site '' V = V := Set.EqOn.image_eq_self fun s m => L.fix s (Set.disjoint_right.1 d m)

namespace Sound
include h r z long

theorem valid : (a.map L.Φ).Valid j' (L.site '' U) v := by
  have d : Disjoint Z a.stop.sites := z.mono_right le_sup_left
  have c := a.stop.const_space h.path.1.mem
  have k : R.Reg 𝒰 w _ (steady j _) := reg_const a.stop.countable (fun c => (h.plain c).mono_left le_sup_left) fun _ => j.on c a.stop.on_space
  exact ⟨h.countable.image _, h.path.off ((Set.disjoint_image_of_injective L.site.injective h.path.disjoint).mono_right (L.image_eq z).ge), L.lies h.source,
    by simpa [Set.image_union, L.image_eq d] using L.lies h.rel, (L.mono r h.rel (h.source.apart r k h.path.2.1) (OrderHomClass.mono _ h.le)).trans
      (by rw [L.map_apart r h.source k h.path.2.1, L.const c (On.compl a.stop.on_space d)]; rfl), long⟩

variable (c : Z.Countable)
include c

omit z in
theorem exists_parts (f : ∀ᶠ M in wide F 1, (a.map (limit 𝒰)).Flat M (fun X => limit 𝒰 (steady j X)) ⊤ ⊥) (z : Disjoint Z a.sites) :
    ∀ {j' : PartialFieldEmb F.const K'} (L : Leg 𝒰 R w j Z j') (O : F.Over j') {V : Set Site}, V.Countable → Disjoint (L.site '' (U ∪ a.sites)) V →
      ∃ B W, L.site '' (U ∪ a.sites) ⊆ W ∧ Disjoint W V ∧ (a.map L.Φ).Parts O B W (partSize S v a.path.length) := by
  obtain ⟨W, k, f⟩ := f.and ((eventually_plain (R := R)).and ((eventually_wide 1 c).and (eventually_off (h.countable.union (countable_sitesOf (a.stop :: a.path))))))
  intro _ L O V u
  rw [Set.image_union, L.image_eq z]
  refine (h.valid r L z long).exists_parts O (w := max 1 1) k (fun M m => ?_) u
  obtain ⟨f, p, m, d⟩ := f M m
  simpa using (h.flat r L z (fun _ => m.mem) (fun _ => m.le) p (sites_unit M ▸ m.off) d (V := ∅) (E := fun _ => ⊤) (ξ := fun _ => ⊥) (by simp) (fun _ => by simp) (by simp)
    (by simp) (fun _ => Class.top _) (fun _ => Class.bot _) (by simpa using! f)).1

variable (int : Integrable e) (p : (a.map L.Φ).Parts O B W s) (sub : L.site '' (U ∪ a.sites) ⊆ W)
include int p sub

theorem pairsTo {s'} (k : b.Sound 𝒰 R w j V v') (z' : Disjoint Z b.sites) (long' : 2 * G.m < b.path.length) (q : (b.map L.Φ).Parts O B' W' s')
    (sub' : L.site '' (V ∪ b.sites) ⊆ W') (d : Disjoint W W') (le : Cyc.width G (max s s') ≤ big)
    (f : ∀ᶠ M in wide F big, ∀ g, (a.map (limit 𝒰)).Flat₂ (b.map (limit 𝒰)) M g fun X => limit 𝒰 (steady j X)) :
    PairsTo 𝒰 R w j a b e big (∑ i, ∑ k, a.coef i * b.coef k * Cyc.pair j' e (B i) (B' k)) := by
  have x i := (p.isBundle i).mono (le_max_left s s')
  have y i := (q.isBundle i).mono (le_max_right s s')
  have poly := @(Sheaf.exists_reach G (Unit ⊕ Unit) Unit (Cyc.size G Unit (max s s') * Cyc.size G Unit (max s s'))).choose_spec
  obtain ⟨_, u, f⟩ := f.and <| (eventually_plain (R := R)).and <| (eventually_wide 1 c).and <| 
    (eventually_wide _ (p.countable.union q.countable) (le_max_of_le_right (le_of_max_le_right le))).and <|
    (eventually_off (h.countable.union (countable_sitesOf (a.stop :: a.path)))).and (eventually_off (k.countable.union (countable_sitesOf (b.stop :: b.path))))
  rw [← Fintype.sum_prod_type']
  refine extrapolates O int _ (x ·.1) (y ·.2) u fun M g m => ?_
  obtain ⟨f, pl, m, far, da, db⟩ := f M m
  obtain ⟨flat, pairs⟩ := h.flat₂ r L z (fun _ => m.mem) (fun _ => m.le) pl (sites_unit M ▸ m.off) da k z' db ((d.mono sub sub').of_image) (f g)
  rw [Set.image_union, L.image_eq z] at sub
  rw [Set.image_union, L.image_eq z'] at sub'
  have off := O.tuple_sites m.mem ▸ far.off
  have va := h.valid r L z long
  have vb := k.valid r L z' long'
  convert pairs using 1
  rw [va.pairing O vb (d.mono sub sub') ⟨m.mem, m.le, far.off.mono_left (Set.union_subset_union sub sub')⟩ flat, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  rw [(p.represents i).pairing (q.represents l) d off (poly ((x i).box (y l) O) _ _).1 (fun _ => O.ground.subset (O.hom.mem m.mem))
    fun _ => by simpa [O.hom.width_eq m.mem] using far.le]
  erw [O.tuple_unit (B i).mem, O.tuple_unit (B' l).mem]
  simp [coef, p.frame, q.frame, O.hom.width_eq m.mem, Cyc.poly, last]; ring

theorem meetsTo {s'} {y : Cyc (FieldUltrapower 𝒰 K) F} {X : I → K.Sub Unit} (k : (y.map L.emb).IsBundle j' s') (lim : ulim 𝒰 X = y.rel) (valid : ∀ i, (y.at' (X i)).Valid V)
    (count : V.Countable) (plain : R.Plain V) (z' : Disjoint Z V) (d : Disjoint W V)
    (le : Cyc.width G (max s s') ≤ big) (f : ∀ᶠ M in wide F (max big ‖y.frame.width‖), ∀ g : G,
      (a.map (limit 𝒰)).Flat M (fun X => limit 𝒰 (steady j X)) (fun _ => udiag 𝒰 K (j y.frame.space))
      fun _ => (y.term ((udiag 𝒰 K).compPartialFieldEmb j)).null ((udiag 𝒰 K).compPartialFieldEmb j) ((M.frame ()).translate g⁻¹)) :
    MeetsTo 𝒰 R w j a e big y X (∑ i, a.coef i * Cyc.pair j' e (B i) (y.map L.emb)) := by
  have x i := (p.isBundle i).mono (le_max_left s s')
  replace k := k.mono (le_max_right s s')
  obtain ⟨i₀⟩ := 𝒰.neBot.nonempty
  have val : (y.map L.emb).Valid V := (valid i₀).at' (L.emb.on (lim ▸ on_ultralimit (.of_forall (valid · |>.on))))
  have poly := @(Sheaf.exists_reach G (Unit ⊕ Unit) Unit (Cyc.size G Unit (max s s') * Cyc.size G Unit (max s s'))).choose_spec
  obtain ⟨_, u, f⟩ := f.and <| (eventually_plain (R := R)).and <| (eventually_wide 1 c).and <| 
    (eventually_wide _ (p.countable.union count) (le_max_of_le_right (le_max_of_le_left (le_of_max_le_right le)))).and <|
    (eventually_off (h.countable.union (countable_sitesOf (a.stop :: a.path)))).and (eventually_root y val.fits count)
  refine extrapolates O int _ x (fun _ => k) u fun M g m => ?_
  obtain ⟨f, pl, m, far, da, root⟩ := f M m
  have null : ulim 𝒰 (fun i => ((y.at' (X i)).term j).null j ((M.frame ()).translate g⁻¹)) =
    (y.term ((udiag 𝒰 K).compPartialFieldEmb j)).null ((udiag 𝒰 K).compPartialFieldEmb j) ((M.frame ()).translate g⁻¹) := by simp [Cyc.Term.null, Cyc.Term.top, Cyc.term, lim]
  obtain ⟨flat, meets⟩ := h.flat r L z (fun _ => m.mem) (fun _ => m.le) pl (sites_unit M ▸ m.off) da count plain z' (d.mono sub (L.image_eq z').le).of_image
    (fun _ => On.mono (Cyc.on_space y.mem) val.sites) (fun i => Set.union_comm .. ▸ sites_unit M ▸ ((valid i).term (j := j)).on_null (root.translate g⁻¹))
      (by rw [null]; exact f g)
  rw [show L.emb (ulim 𝒰 fun _ => j y.frame.space) = ((y.map L.emb).term j').top j' by simp [Cyc.Term.top, Cyc.term, L.agrees (F.const_space y.mem)],
    null, show L.emb ((y.term _).null ..) = ((y.map L.emb).term j').null j' ((M.frame ()).translate g⁻¹) by
      simp [Cyc.Term.null, Cyc.Term.top, Cyc.term, L.agrees (F.const_space y.mem), L.agrees (F.const_space m.mem),
        L.agrees (show F.const (Frame.D _ y.frame y.cell) from val.const_D (root.translate g⁻¹))]] at flat meets
  rw [Set.image_union, L.image_eq z] at sub
  convert meets using 1
  rw [(h.valid r L z long).meeting O val.term (d.mono_left sub) ⟨m.mem, m.le, far.off.mono_left (sub.trans le_sup_left)⟩ root flat, Finset.mul_sum, ← O.sheaf_term]
  refine sum_congr rfl fun i _ => ?_
  rw [(p.represents i).pairing ((k.sheaf O).isOver.represents (O.liesOn val)) d (O.tuple_sites m.mem ▸ far.off) (poly ((x i).box k O) _ _).1
    (fun _ => O.ground.subset (O.hom.mem m.mem)) fun _ => by simpa [O.hom.width_eq m.mem] using far.le]
  erw [O.tuple_unit (B i).mem, O.tuple_unit y.mem]
  simp [coef, p.frame, O.hom.width_eq m.mem, Cyc.poly, last]; ring

end Sound
end Arm
end SteinbergForms.Lifting.Field
