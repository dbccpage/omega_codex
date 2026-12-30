import Gln.GaussianModel.SteinbergForms.Crossing.Sections.ThinPathLimit
import Gln.GaussianModel.SteinbergForms.Descent.Classes.CommonFramePairing
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Asymptotics Filling Cover Lifting _root_.SteinbergForms.Cycle
variable {G : DimGroup}

theorem Late.of_isBundle_sheaf {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {T ψ X w l} (b : (sheaf T ψ X).IsBundle F w) :
    Late F w l T ψ fun _ => X := ⟨b.within, fun _ => b.const, fun x u o z d i => (split_at b u (o 0) z d x i).mono fun _ h ε p =>
  .of_forall fun _ => (h ε p).imp fun _ => .imp fun _ => And.right⟩

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {Y : Fibre n K} {Z : Y.Pt → Bool} {S : Set Site}
  {𝒢 : Gauge Y Z S} {F : Far 𝒢.parts q} {D : Filling.Divisor n} {α : ℕ → Cell G} {k : ℕ}

def Mapping.size (μ : Mapping G Y) (k : ℕ) : ℝ := reach G Unit (max (reach G Unit ((k + 1) * 2)) μ.V.bound)

namespace Mapping.Row
variable {μ : Mapping G Y} (ρ : μ.Row S)

theorem exists_bundle (one : ∀ r a, (ρ.T r).width a ∈ Set.Icc 1 2) (slim : ∀ r, Cyc.FitsUnitWidthFrames μ.V (α r)) (k) : ∃ f : K.Map Unit Unit, On (ρ.T k).sitesᶜ f.graph ∧ f.range = ρ.chain.source k ∧
    (sheaf (ρ.T k) (α k) ((ρ.T k).space ⊓ f.preimage ((ρ.links α (Class.bot _)).rel k))).IsBundle μ.var.toGround (μ.size k) := by
  let X (r) : Cycle.Term K G μ.P Unit Unit := ⟨(sheaf (ρ.T r) (α r) ⊥).term.toStop, ρ.chain.source r, (ρ.links α (Class.bot _)).rel r⟩
  have s (r) : (X r).IsSlim μ.var.toGround 2 := ⟨fun _ => ρ.mem r, fun _ => one r, fun _ => (slim r).1, fun _ => (slim r).2⟩
  have sites (r) : (X r).sites = (ρ.T r).sites := Set.iUnion_const (ι := Unit) (ρ.T r).sites
  have hang (r) : (X r).hang (X (r + 1)).toStop = X (r + 1) := by
    have := (ρ.T (r + 1)).D_le_left (ρ.T r) (α r); have := (ρ.T (r + 1)).D_le_right (ρ.T r) (α r)
    simp [X, Cycle.Term.hang, Cycle.Term.top, Cycle.Term.null, Stop.edgeDiagonal, Tuple.space, Chain.source, Chain.Links.rel, Sheaf.term, inf_eq_right.2 (le_inf this ‹_›)]
  obtain ⟨l, len, p, e, sub⟩ : ∃ l, l.length = k ∧ IsPath μ.var.toGround 2 (ρ.U 0) l ∧ (X 0).along l = X k ∧ ρ.U 0 ∪ sitesOf l ⊆ ρ.U k := by
    induction k with
    | zero => exact ⟨[], rfl, trivial, rfl, by simp⟩
    | succ k h =>
      obtain ⟨l, len, p, e, sub⟩ := h
      refine ⟨l ++ [(X (k + 1)).toStop], by simp [len], isPath_append.2 ⟨p, s _, sites _ ▸ (ρ.off k).mono_left sub, trivial⟩, by rw [← hang, ← e]; simp [Cycle.Term.along], ?_⟩
      have := (ρ.sub k).2.1; have := (ρ.sub (k + 1)).1
      simp only [sitesOf_append, sitesOf_cons, sitesOf_nil, sites]; grind
  have zero : (X 0).rel = ⊥ := inf_bot_eq _
  have valid : (X 0).Valid μ.var.toGround (ρ.U 0) := ⟨(s 0).mem, (s 0).fits (s 0), ⟨Class.top _, zero ▸ Class.bot _⟩, sites 0 ▸ (ρ.sub 0).1, Class.top _, zero ▸ Class.bot _, zero ▸ bot_le⟩
  have good := Cycle.Term.isGood_path valid (s 0) zero p
  rw [e, len] at good
  obtain ⟨R, f, b, -, o, range, eq⟩ := good.exists_sheaf (e ▸ (valid.along (s 0) p).1)
  exact ⟨f, sites k ▸ o, range, (show R = (ρ.T k).space ⊓ f.preimage _ by simpa [X, Tuple.space, Sheaf.term] using eq) ▸ b⟩

theorem exists_stable_pathRelations_defect_eq_zero [HasRationals K] (one : ∀ r a, (ρ.T r).width a ∈ Set.Icc 1 2) (slim : ∀ r, Cyc.FitsUnitWidthFrames μ.V (α r)) (three : 2 < n) (count : Sᶜ.Countable) (long : F.IsLong)
    (cut : Y.HasCut Z q) (big : n ^ 3 • μ.orders (μ.size k) ≤ Divisor.deg D) :
    ∃ s : (𝒢.rep D).Stable (ρ.pathRelations α (Class.bot _) D k), ∀ W, Piece.defect ⟨𝒢.adic D, s⟩ W = 0 := by
  obtain ⟨f, o, range, b⟩ := ρ.exists_bundle one slim k
  unfold pathRelations
  obtain ⟨le, on⟩ := (ρ.links α (Class.bot _)).rel_valid k
  generalize (ρ.links α (Class.bot _)).rel k = X at *
  have ⟨sub, _, sub'⟩ := ρ.sub k
  obtain ⟨V, off, c, fixed⟩ := o
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint (ρ.countable k) c (count.union Y.countable) (by grind)
  have source := On.mono (ρ.chain.on_source k) Set.sdiff_subset
  have o : On ((S \ Y.sites) \ (ρ.T k).sites) ((perm g).onMap f).graph := On.mono (S := g '' V) (by have : On V f.graph := ⟨V, le_rfl, c, fixed⟩; rw [← GaussianFoundations.Hom.map_graph]; simpa [-GaussianFoundations.Hom.map_graph] using this) fun _ m =>
    ⟨by grind, fun i => m.elim fun s h => off h.1 (g.injective (h.2.trans (fix _ (sub i)).symm) ▸ i)⟩
  have late : Late μ.var.toGround (μ.size k) (hyperfilter ℕ) (ρ.T k) (α k) fun _ => (ρ.T k).space ⊓ ((perm g).onMap f).preimage X := .of_isBundle_sheaf <| by
    convert b.move g using 1
    ext1 <;> simp [Frame.move_eq_self _ fun s m => fix s (sub m), On.fixed on fix, On.fixed (On.mono (Frame.on_space _) sub) fix, funext_iff]
  have rel : On (S \ Y.sites) ((ρ.T k).space ⊓ ((perm g).onMap f).preimage X) :=
    Class.inf _ (On.mono (Frame.on_space _) (sub.trans sub')) (Class.HasMap.preimage (On.mono o Set.sdiff_subset) (On.mono on sub'))
  have h : Retract S (ρ.T k).sites (hyperfilter ℕ : Filter ℕ) (ρ.kernel k (α k)) (ρ.T k).space (ρ.chain.source k) (fun _ => X) (fun _ => (perm g).onMap f) (μ.orders (μ.size k)) :=
    ⟨Frame.countable _, sub.trans sub', Frame.on_space _, fun _ => ⟨Frame.K_le .., Frame.on_K ..⟩, (ρ.reads ..).1, fun _ => ⟨le, On.mono on sub'⟩, fun _ => o,
      tendsto_const_nhds_iff.2 (by rw [← On.fixed source fix, ← range]; simp), inf_left_idem (ρ.T k).space _ ▸ late.split_on (fun _ => μ.covering) three μ.pos (fun _ => μ.stretch) tendsto_id
        fun _ => ⟨((ρ.apart k).mono_right sub).symm, On.mono rel (Set.sdiff_subset_compl ..)⟩⟩
  obtain ⟨x, -, has⟩ := h.split.exists_number (Z := fun _ => Z) (fun _ => cut) big
  obtain ⟨U, inside, u, fixed⟩ := rel
  simp only [ends, ρ.mixed_inf]
  have st := stable_ends (D := D) 𝒢 h.reads (fun y => On.mono (h.kernel y).2 (h.sub.trans Set.sdiff_subset)) (On.mono on sub') (On.mono source sub')
  exact ⟨st, fun W => isLittleO_const_const_iff.1 (h.regular 𝒢 big count long (fun _ => st) (tendsto_relations' 𝒢 count long h.split big (fun j => reads_two h.reads (h.off j))
    (bounded_two h.off) cut (u.union h.countable) ((Set.union_subset inside h.sub).trans Set.sdiff_subset)
    (fun _ => Option.rec (fun _ => On.inl ⟨U, le_rfl, u, fixed⟩) fun _ y => On.inr (h.kernel y).2) has).1 W)⟩

end Mapping.Row
end SteinbergForms.Sections
