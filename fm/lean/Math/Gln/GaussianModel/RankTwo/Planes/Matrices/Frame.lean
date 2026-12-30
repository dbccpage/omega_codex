import Gln.GaussianModel.RankTwo.Planes.Matrices.AdditiveFunctor
import Gln.GaussianModel.RankTwo.Planes.Matrices.Size
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.CoordinateRanks

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Matrix Topology Reduction
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Motives.Fields (layer)
variable {τ : Scale} {Q : Width τ} {ι ι' : τ → Type} {κ κ' μ : Type} [Finite κ] [Finite κ'] [Finite μ] [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)]

theorem mem_of_rk_tens {L : Lin} [Ranked L] {f : L.Map Unit Unit} {Y : L.Sub μ} (h : rk (f.graph.tens Y) = rk f.graph * rk Y) {x} (m : x ∈ Y) :
    (fun m => f (fun _ => x m) ()) ∈ Y := by
  let p : Mat ((Unit ⊕ Unit) × μ) μ := .pull (.inl (), ·)
  have eq {v} (m : v ∈ f.graph.tens Y) (k : μ) : f (fun _ => p.app v k) () = v (.inr (), k) := by
    simpa [p] using congrFun (Lin.Map.mem_graph.1 ((Lin.Sub.mem_tens.1 m).1 k)) ()
  have inj : f.graph.tens Y ⊓ .ker p = ⊥ := bot_unique fun v m => by
    have z : p.app v = 0 := m.2
    refine funext fun | (.inl (), k) => by simpa [p] using congrFun z k | (.inr (), k) => by simp [← eq m.1, z]
  have := rk_exact p (f.graph.tens Y)
  obtain ⟨v, n, rfl⟩ := (eq_of_le_of_rk_le (show (f.graph.tens Y).map p ≤ Y from Lin.Sub.map_le_iff.2 fun v m => by simpa [p] using (Lin.Sub.mem_tens.1 m).2 _)
    (by simpa [inj, h] using this.ge)).ge m
  simpa only [eq n] using (Lin.Sub.mem_tens.1 n).2 _

variable {L L' : Lin} [World L] [World L'] {W : AllFields τ L} {D V : L.Div}

theorem redMap_eq [Reductions L] {f : L.Map κ κ'} {g : (Red V).Map κ κ'} (h : Reduces (red V) f g) : red V f.graph = g.graph ∧ redMap V f = g := by
  have : g.graph = red V f.graph := Lin.Sub.ext fun v => by
    rw [← Sum.elim_comp_inl_inr v]; exact Lin.Map.rel_graph.trans (h.rel_iff (fun _ _ => Lin.Map.rel_graph) _ _).symm
  exact ⟨this.symm, Lin.Map.graph_injective ((Classical.epsilon_spec (p := fun g : (Red V).Map κ κ' => g.graph = _) ⟨g, this⟩).trans this.symm)⟩

theorem reduces_redMap [Reductions L] {f : L.Map κ κ'} {u} (h : Reduces (red V) f u) : Reduces (red V) f (redMap V f) := by
  rwa [(redMap_eq (g := ⟨u, _, h.choose_spec.2⟩) h).2]

namespace Frame
variable (F : Frame W Q) (A : Space Q ι κ) (B : Space Q ι' κ') {a a' : ∀ i, Matrix (ι' i) (ι i) Qbar}

variable (W) in
theorem exists_of_chart (R : Chart fun i => Fin (Q i)) (full : W.rat.act (R.kernel fun _ => 1) = 1) : ∃ F : Frame W Q, F.chart = R := by
  let Rep (a : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Qbar) (f : L.Map Unit Unit) := ∀ᶠ n in atTop, ∃ b, Adic.Admissible b ∧
    (∀ᶠ i in τ.𝒰, a i = (b i).map (algebraMap (layer n) Qbar)) ∧ f = (W.wide (algebraMap (layer n) Qbar)).act (R.kernel b)
  have rep {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) {a b} (m : Adic.Admissible b) (h : ∀ᶠ i in τ.𝒰, (a : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Qbar) i = (b i).map e) :
      Rep a ((W.wide e).act (R.kernel b)) := (Adm.eventually_layer e).mono fun n ⟨f, k⟩ => by
    subst k; exact ⟨_, m.map f, h, (W.extends_wide _ f R m).symm⟩
  choose! act spec using fun a (h : Entries Adm a) => show ∃ f, Rep a f from let ⟨_, _, _, e, _, m, k⟩ := h.exists_admissible; ⟨_, rep e m k⟩
  have eq {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) {a b} (m : Adic.Admissible b) (h : ∀ᶠ i in τ.𝒰, (a : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Qbar) i = (b i).map e) :
      act a = (W.wide e).act (R.kernel b) := by
    obtain ⟨n, ⟨c, p, q, r⟩, d, s, t, u⟩ := ((spec a ((Entries.of_admissible e m).congr (h.mono fun _ => Eq.symm))).and (rep e m h)).exists
    rw [r, u]; exact Matrices.act_congr _ R p s ((q.and t).mono fun _ h => Matrix.map_injective (RingHom.injective _) (h.1.symm.trans h.2))
  refine ⟨⟨⟨act, (eq (Rat.castHom _) .one (by simp)).trans full, fun h e => ?_, fun h h' => ?_, fun h h' => ?_⟩, R, fun e _ m => eq e m (by simp)⟩, rfl⟩
  · obtain ⟨n, c, p, q, r⟩ := (spec _ h).exists
    exact r.trans (eq _ p ((e.and q).mono fun _ h => h.1 ▸ h.2)).symm
  all_goals obtain ⟨n, ⟨c, p, q, r⟩, d, s, t, u⟩ := ((spec _ h).and (spec _ h')).exists; rw [r, u]
  · exact (eq _ (p.add s) ((q.and t).mono fun _ h => by rw [h.1, h.2, Matrix.map_add _ (map_add _)])).trans (Matrices.act_add _ R p s)
  · exact (eq _ (p.mul s (Space.block Q).poly) ((q.and t).mono fun _ h => by rw [h.1, h.2, Matrix.map_mul])).trans (Matrices.act_mul _ R p s)

variable (W Q) in
theorem exists_fresh {S : Set Site} (c : S.Countable) : ∃ F : Frame W Q, Disjoint S F.sites := by
  obtain ⟨R, d, full⟩ := Legs.Exact.exists_chart W.rat.toMatrices (Space.block Q).poly (.of_forall fun i => ⟨0, Q.pos i⟩) c
  obtain ⟨F, rfl⟩ := exists_of_chart W R full
  exact ⟨F, d⟩

theorem finite : F.sites.Finite := F.chart.sites.finite_toSet

theorem on_act {a} (h : Entries Adm a) : (On F.sites).HasMap (F.act a) := by
  obtain ⟨_, _, _, e, b, m, k⟩ := h.exists_admissible
  rw [F.act_congr h k, F.act_eq e m]; exact Matrices.on_act _ _ m

theorem on_op (h : Entries Adm a) : (On F.sites).HasMap (F.op A B a) := F.hasMap_op A B fun _ _ => F.on_act (h.part ..)

theorem on_sub : On F.sites (F.sub A) := by classical rw [Acts.sub_eq]; exact (F.on_op A A .one).image (Class.top _)

theorem stable {Y : L.Sub μ} (h : On F.sitesᶜ Y) : F.Stable Y := fun _ e _ => mem_of_rk_tens (Tensor.rk_tens (F.on_act e) h)

theorem mor_act {a} (h : Entries (W.Size D) a) : (F.act a).Mor 0 fun _ => D := by
  obtain ⟨_, _, _, e, b, m, k⟩ := h.adm.exists_admissible
  rw [F.act_congr h.adm k, F.act_eq e m]
  obtain z | ⟨E, s, l⟩ := AllFields.exists_sizeLe e m (h.congr k)
  · rw [Matrices.act_congr _ _ m .zero z, Matrices.act_zero]; exact .zero
  refine Lin.Map.Mor.mono (D := fun _ => 0) (E := fun _ => (W.wide e).divisor E) ?_ (fun _ => le_rfl) fun _ z => l z trivial
  exact Lin.Map.mor_iff.2 ⟨Wide.bdl_graph _ _ m, by rw [Wide.deg_graph _ _ m s]; simp [deg_const]⟩

theorem mor (h : Entries (W.Size D) a) : (F.op A B a).Mor 0 fun _ => D :=
  have := Fintype.ofFinite κ; .of_entries (fun _ _ => F.mor_act (h.part ..)) (F.op_apply A B)

theorem mor_right (h : Entries (W.Size D) a) : ((F.op A B a).right μ).Mor 0 fun _ => D := .pi fun _ => F.mor A B h

theorem mor_left (h : Entries (W.Size D) a) : ((F.op A B a).left μ).Mor 0 fun _ => D :=
  .comp (.ofMat fun _ _ h => by simpa using h _ le_rfl) ((F.mor_right A B h).comp (.ofMat fun _ _ h => by simpa using h _ le_rfl))

theorem bdl_hasMap_op (h : Entries Adm a) : Bdl.HasMap (F.op A B a) := (F.mor A B (W.exists_size h).choose_spec.2).bundle_graph₃

theorem neutral_op (h : Entries (W.Size 0) a) : Neutral.HasMap (F.op A B a) := Lin.Map.mor_zero_iff.1 (F.mor A B h)

theorem neutral_sub : Neutral (F.sub A) := by classical rw [Acts.sub_eq]; exact (F.neutral_op A A .one).image (Class.top _)

theorem _root_.GaussianFoundations.Lin.Map.Mor.ht_ker_add_image {f : L.Map κ κ'} (m : f.Mor 0 fun _ => D) {X} (b : Bdl X) :
    ht (X ⊓ f.ker) + ht (f.image X) ≤ ht X + ddeg D * rk (f.image X) := by
  have := m.exact b
  simp only [Pi.zero_def, deg_const, map_zero] at this; linarith

theorem ht_ker_add_range (h : Entries (W.Size D) a) : ht (F.sub A ⊓ (F.op A B a).ker) + ht (F.op A B a).range ≤ ddeg D * rk (F.op A B a).range := by
  simpa only [F.image_sub A B h.adm, (F.neutral_sub A).2, zero_add] using (F.mor A B h).ht_ker_add_image (F.neutral_sub A).1

theorem ht_ker_le (h : Entries (W.Size D) a) (p : 0 ≤ D) : ht (F.sub A ⊓ (F.op A B a).ker) ≤ ddeg D * rk (F.sub B) := by
  nlinarith [F.ht_ker_add_range A B h, ht_nonneg ((F.mor A B h).bundle_image (Class.top _)), divisor_degree_nonneg p, rk_mono (F.range_le_sub A B h.adm)]

theorem ht_range_le (h : Entries (W.Size D) a) (p : 0 ≤ D) : ht (F.op A B a).range ≤ ddeg D * rk (F.sub A) := by
  nlinarith [F.ht_ker_add_range A B h, ht_nonneg (Bdl.inf (F.neutral_sub A).1 ((F.mor A B h).bundle_preimage₂ (Class.bot _))), divisor_degree_nonneg p,
    F.image_sub A B h.adm ▸ (F.op A B a).rk_image_le (F.sub A)]

theorem ht_graph_le (h : Entries (W.Size D) a) (p : 0 ≤ D) : ht (F.op A B a).graph ≤ ddeg D * rk (F.sub A) := by
  classical
  let g := (1 : L.Map κ κ).pair (F.op A B a)
  have m : g.Mor 0 fun _ => D := ((Lin.Map.Mor.one (D' := fun _ => D) fun _ => p).pair (F.mor A B h)).mono (fun _ => le_rfl) (by simp)
  have n : Neutral ((F.op A A fun _ => 1).ker.prod (⊥ : L.Sub κ')) := Class.prod _ ((F.neutral_op A A .one).preimage (Class.bot _)) (Class.bot _)
  have b := F.neutral_sub A
  have : (F.op A B a).graph = g.image (F.sub A) ⊔ (F.op A A fun _ => 1).ker.prod ⊥ := by
    refine le_antisymm (fun v m => ?_) (sup_le (Lin.Map.image_le_iff.2 fun x _ => by simp [g, Lin.Map.mem_graph]) fun v m => ?_)
    · refine Lin.Sub.mem_sup.2 ⟨_, Lin.Map.mem_image.2 ⟨_, F.op_mem A A .one (fun k => v (.inl k)), rfl⟩, _, ?_, add_sub_cancel ..⟩
      simp [g, ← Pi.sub_def, Acts.op_op, h.adm, Lin.Map.mem_graph.1 m, Pi.zero_def]
    · simp only [Lin.Sub.mem_prod, Lin.Map.mem_preimage, Lin.Sub.mem_bot] at m
      simpa [Lin.Map.mem_graph, m] using (F.op_op A A B h.adm .one fun k => v (.inl k)).symm
  rw [this]
  nlinarith [ht_sup_le (m.bundle_image b.1) n.1, n.2, b.2, m.ht_ker_add_image b.1, ht_nonneg (Bdl.inf b.1 (m.bundle_preimage₂ (Class.bot _))), divisor_degree_nonneg p,
    g.rk_image_le (F.sub A)]

def map (φ : Ext L L') : Frame (W.map φ) Q := ⟨F.toActs.map φ.toHom, F.chart, fun e _ m => congrArg φ.onMap (F.act_eq e m)⟩

def move (g : Equiv.Perm Site) : Frame W Q := ⟨F.toActs.map (perm g).toHom, F.chart.move g, fun e _ m =>
  Lin.Map.graph_injective (by rw [Acts.map_act, F.act_eq e m, ← Matrices.perm_act _ _ g m, Hom.map_graph])⟩

@[simp] theorem sites_map (φ : Ext L L') : (F.map φ).sites = F.sites := rfl
theorem op_map (φ : Ext L L') : (F.map φ).op A B a = φ.onMap (F.op A B a) := F.map_op A B _
theorem sub_map (φ : Ext L L') : (F.map φ).sub A = φ (F.sub A) := F.map_sub A _
@[simp] theorem sites_move (g) : (F.move g).sites = g '' F.sites := Finset.coe_image
theorem op_move (g) : (F.move g).op A B a = (perm g).onMap (F.op A B a) := F.map_op A B _
theorem sub_move (g) : (F.move g).sub A = perm g (F.sub A) := F.map_sub A _

private theorem exists_poles (p : 0 ≤ V) (h : Entries (W.SizeAt V D) a) : ∃ U, U ⊓ V = 0 ∧ -U ≤ 0 ∧ Entries (W.Size (U + D)) a := by
  obtain ⟨E, l, h, -⟩ := h.exists_size
  refine ⟨(E - D) ⊔ 0, Subtype.ext <| funext fun z => ?_, neg_nonpos.2 le_sup_right, h.mono fun _ h => h.mono (sub_le_iff_le_add.1 le_sup_left)⟩
  have : 0 ≤ V.1 z := p z
  have : V.1 z ≠ 0 → _ := l z
  change min (max (E.1 z - D.1 z) 0) (V.1 z) = 0; grind

variable [Reductions L]

theorem reduces_act {a} (h : Entries (W.Integral V) a) : Reduces (red V) (F.act a) (redMap V (F.act a)) := by
  by_cases p : PosDiv V
  · obtain ⟨U, d, z, h⟩ := exists_poles p.1 h
    exact reduces_redMap ((F.mor_act h).reduces d (fun _ => z) (by simp))
  · exact reduces_redMap ((keeps_red fun h => (p h).elim).reduces fun _ _ => Lin.Map.rel_graph).choose_spec

variable (V) in
def mod : Acts Q (W.Integral V) (Red V) where
  act a := redMap V (F.act a)
  act_one := (redMap_eq (by rw [F.act_one]; exact .id)).2
  act_congr h e := by rw [F.act_congr h.adm e]
  act_add h h' := (redMap_eq (by rw [F.act_add h.adm h'.adm]; exact (F.reduces_act h).add (F.reduces_act h'))).2
  act_mul h h' := (redMap_eq (by rw [F.act_mul h.adm h'.adm]; exact (F.reduces_act h).comp (F.reduces_act h'))).2

theorem reduces (h : Entries (W.Integral V) a) : Reduction.Reduces (red V) (F.op A B a) ((F.mod V).op A B a) := by
  have := Fintype.ofFinite κ; have := Fintype.ofFinite κ'
  rw [funext₂ (F.op_apply A B), funext₂ ((F.mod V).op_apply A B)]
  exact .blocks (u := fun l k x => F.act (A.part B a l k) (fun _ => x) ()) (u' := fun l k x => (F.mod V).act (A.part B a l k) (fun _ => x) ())
    fun l k => F.reduces_act (h.part A B l k)

theorem red_graph (h : Entries (W.Integral V) a) : red V (F.op A B a).graph = ((F.mod V).op A B a).graph := (redMap_eq (F.reduces A B h)).1

theorem reduces_right (h : Entries (W.Integral V) a) : Reduces (red V) ((F.op A B a).right μ) (((F.mod V).op A B a).right μ) := by
  classical
  have := Fintype.ofFinite μ
  simpa only [Acts.op_right] using F.reduces (A.copies μ) (B.copies μ) (Entries.one.kronecker h fun _ _ => RingClosed.mul)

theorem reduces_left (h : Entries (W.Integral V) a) : Reduces (red V) ((F.op A B a).left μ) (((F.mod V).op A B a).left μ) :=
  (Reduces.mat _).comp ((F.reduces_right A B h).comp (.mat _))

@[simp] theorem red_sub : red V (F.sub A) = (F.mod V).sub A := by
  classical
  refine eq_of_le_of_rk_le (fun x m => ?_) (by rw [Spec.rk_eq, Acts.rk_sub _ _ (F.ratio_sub A)])
  simpa [Acts.mem_sub, sub_eq_zero] using ((F.reduces A A .one).sub .id).mapsTo (Y := ⊥) (by simp [Acts.mem_sub, sub_eq_zero]) x m

theorem mod_eq_zero (p : PosDiv V) (h : Entries (W.Vanishes V) a) : (F.mod V).op A B a = 0 := by
  obtain ⟨U, d, z, s⟩ := exists_poles p.1 h
  exact DFunLike.coe_injective ((F.reduces A B (h.mono fun _ h => h.integral_of_vanishes p.1)).unique
    ((F.mor A B s).reduces_zero d (fun _ => z) (fun _ => (sub_eq_add_neg ..).ge) p))

theorem mod_congr (p : PosDiv V) (h : Entries (W.Integral V) a) (e : Entries (W.Vanishes V) fun i => a i - a' i) : (F.mod V).op A B a = (F.mod V).op A B a' := by
  simpa [F.mod_eq_zero A B p e] using ((F.mod V).op_sub A B h (e.mono fun _ h => h.integral_of_vanishes p.1)).symm

theorem redOn_op (h : Entries (W.Integral V) a) : (RedOn V F.sites).HasMap ((F.mod V).op A B a) := by
  rw [Class.HasMap, ← F.red_graph A B h]; exact On.redOn (F.on_op A B h.adm)

theorem stable_mod {Y : (Red V).Sub μ} (h : RedOn V F.sitesᶜ Y) : (F.mod V).Stable Y := by
  refine (show RedOn V F.sitesᶜ ≤ (F.mod V).Stable from sInf_le ⟨fun μ _ => ?_, fun μ _ Y o a e _ => mem_of_rk_tens ?_⟩) h
  · have (a : _) : IsClosed {Y : (Red V).Sub μ | ∀ x ∈ Y, (fun m => (F.mod V).act a (fun _ => x m) ()) ∈ Y} := by
      simpa [SetLike.le_def] using isClosed_le continuous_id
        ((Lin.Map.ofMat (.pull (·, ()))).comp ((((F.mod V).act a).right μ).comp (.ofMat (.pull Prod.fst)))).continuous_preimage
    convert isClosed_iInter fun a => isClosed_iInter fun _ : Entries (W.Integral V) a => this a
    simp [Acts.Stable, Set.ext_iff]
  · rw [Spec.rk_eq]; exact rk_tens_red (by simpa only [Acts.op_block] using! F.redOn_op (.block Q) (.block Q) e) o

end Frame
end RankTwoForms.Planes
