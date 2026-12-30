import Gln.GaussianModel.SteinbergForms.Descent.Words.SampleStage
import Gln.GaussianModel.SteinbergForms.Descent.Words.Bundle

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Descent
open Minors.Modules (Plain Cuts factors on_D)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P K D J : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {k F : S.Ground}
  [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D] [Fintype J] {U V Q : Set Site} {α : Cell G} {Y : Sheaf Ω G P Unit} {E : Sheaf Ω G P Bool}
  {M N : Frame Ω G P} {Z : Ω.Sub Unit}
set_option linter.unusedSectionVars false

theorem exists_packing {k : SubField Ω} (r : k.Rich) (ι : Type) [Finite ι] [Nonempty ι] (c : Q.Countable) : ∃ Φ : Ω.Sub (ι ⊕ Unit), k Φ ∧ IsPacking Φ ∧ On Qᶜ Φ := by
  obtain ⟨Φ, a, b⟩ := r.packings ι; obtain ⟨g, o⟩ := exists_on_compl c Φ
  exact ⟨_, k.perm_mem g ‹_›, .perm ‹_› g, o⟩

theorem exists_corank {R : Obj Ω} {X} (c : Q.Countable) (l : U ⊆ Q) (top : On Qᶜ R.top) (rel : On Uᶜ R.rel) (x : On Qᶜ X) (le : X ≤ R.rel) : ∃ ζ ξ, ξ ≤ ζ ∧ On Uᶜ ζ ∧
    On Qᶜ ξ ∧ exc ⊤ ξ = exc R.top X ∧ ∀ ⦃E Z⦄, On Q E → On Q Z → exc (E ⊓ R.top) (Z ⊔ R.rel) = exc E (Z ⊔ ζ) := by
  obtain ⟨C, -, o, i⟩ := (rich_top : (⊤ : SubField Ω).Rich).exists_isCompl_off auxiliaryOperator_top c top
  have key {X} (l : X ≤ R.top) ⦃E Z⦄ (e : On Q E) (z : On Q Z) : exc (E ⊓ R.top) (Z ⊔ X) = exc E (Z ⊔ (X ⊔ C)) := by
    have a := (On.indep_compl e top).inf_sup (On.indep_compl e o); have b := inf_sup_pow (On.indep_compl z top).symm (On.indep_compl z o).symm
    rw [i.sup_eq_top, inf_top_eq] at a; rw [i.inf_eq_bot, bot_sup_eq, pow_unit] at b
    refine le_antisymm (le_trans (quotRank_le_of_inf_le ?_) (excess_mono₃ (inf_le_left (b := R.top)) le_rfl))
      ((excess_mono₃ (a.trans_le (sup_le_sup_left inf_le_right _)) (sup_assoc ..).le).trans (excess_sup_right_le ..))
    grw [inf_le_right (a := E), inf_comm, sup_left_comm, sup_inf_assoc_of_le _ l, sup_comm]
    exact sup_le_sup_right ((le_inf (inf_le_right.trans le_sup_left) (inf_le_left.trans (sup_comm ..).le)).trans b.ge) _
  exact ⟨R.rel ⊔ C, X ⊔ C, sup_le_sup_right le _, by sites, by sites, by simpa using (key (le.trans R.le) (Class.top _) (Class.bot _)).symm, key R.le⟩

variable (Y M) in
def stalk : Ω.Sub Unit := Y.space ⊓ Y.rel ⊔ M.D (Y.frame ()) (Y.cell ())

theorem stalk_le : stalk Y M ≤ Y.space := sup_le inf_le_left (Finset.le_inf fun _ _ => Frame.D_le_right ..)
theorem stalk_eq (A : Star J k) : Y.space ⊓ marks (fun _ => A) Y none = stalk Y (A.frame none) := by simpa [marks, stalk] using stalk_le (Y := Y) (M := A.frame none)

structure IsStar (X : Diagram Ω (Finset K)) (A : Star (K ⊕ D) k) (Y : Sheaf Ω G P Unit) (α : Cell G) (p : Finset D) (c μ : ℝ) : Prop where
  obj (s : Finset K) : X.obj s = .of Y.space (stalk Y (A.frame none) ⊔ A.rel α (s.disjSum p))
  unit : X.unit = c * (A.frame none).unit * μ ^ #p

variable (Y E M N) in
def chain : Ω.Sub Unit := stalk Y M ⊔ (E.space ⊓ E.rel ⊔ (N.D (E.frame true) (E.cell true) ⊔ M.D (E.frame false) (E.cell false)))

theorem on_chain (y : Y.LiesOn Q) (e : E.LiesOn Q) (m : M.sites ⊆ Q) (n : N.sites ⊆ Q) : On Q (chain Y E M N) :=
  Class.sup _ (Class.sup _ (Class.inf _ y.space y.rel) (on_D m (y.frame _))) (Class.sup _ (Class.inf _ e.space e.rel) (Class.sup _ (on_D n (e.frame _)) (on_D m (e.frame _))))

theorem exists_factors (y : Y.LiesOn U) (e : E.LiesOn V) (d : Disjoint U V) (m : Disjoint (U ∪ V) M.sites) : ∃ T : Minors.Modules.Factors Ω (Bool ⊕ Bool),
    Cuts T Y.space ∧ Cuts T E.space ∧ Cuts T M.space ∧ (∀ {Z}, On (U ∪ V ∪ M.sites)ᶜ Z → Plain T Z) ∧ Plain T (E.space ⊓ E.rel) ∧
      ∀ {N}, N = M ∨ Disjoint N.sites (U ∪ V ∪ M.sites) → Plain T (stalk Y N) ∧ ∀ b, Plain T (N.D (E.frame b) (E.cell b)) := by
  have ⟨m₁, m₂⟩ := Set.disjoint_union_left.1 m
  let T : Tuple Ω G P (Bool ⊕ Bool) := ⟨Sum.elim E.frame (cond · (Y.frame ()) M), by
    have a (b) := d.mono (y.frame ()) (e.frame b); have b (b) := m₂.mono_left (e.frame b); have c := m₁.mono_left (y.frame ())
    rintro (i | _ | _) (j | _ | _) n
    exacts [E.disjoint (by simpa using n), b i, (a i).symm, (b j).symm, (n rfl).elim, c.symm, a j, c, (n rfl).elim]⟩
  have sub : T.sites ⊆ U ∪ V ∪ M.sites := Set.iUnion_subset (by rintro (b | _ | _) x h; exacts [.inl (.inr (e.frame b h)), .inr h, .inl (.inl (y.frame _ h))])
  refine ⟨factors T, .finsetInf fun _ _ => .frame (factors T) (.inr true), .finsetInf fun b _ => .frame (factors T) (.inl b), .frame (factors T) (.inr false),
    fun o => .off o fun i => disjoint_compl_left.mono_right ((T.subset_sites i).trans sub), .of ?_, fun {N} h => ?_⟩
  · have o := Class.inf _ e.space e.rel
    rintro (b | _ | _); exacts [.inl (inf_le_left.trans (inf_le (mem_univ b))), .inr (On.compl o m₂.symm), .inr (On.compl o (d.mono_left (y.frame _)))]
  have k (i ψ) := Plain.D (T := T) (A := N) (h.imp (⟨.inr false, ·.symm⟩) (·.mono_right sub)) (.inl ⟨i, rfl⟩) ψ
  have o := Class.inf _ y.space y.rel
  refine ⟨.sup (.of ?_) (k (.inr true) _), fun b => k (.inl b) _⟩
  rintro (b | _ | _); exacts [.inr (On.compl o (d.symm.mono_left (e.frame b))), .inr (On.compl o m₁.symm), .inl (inf_le_left.trans (inf_le (mem_univ ())))]

theorem inf_chain (y : Y.LiesOn U) (e : E.LiesOn V) (d : Disjoint U V) (m : Disjoint (U ∪ V) M.sites) (n : Disjoint N.sites (U ∪ V ∪ M.sites)) {Z'}
    (z : On (U ∪ V ∪ M.sites)ᶜ Z) (z' : On (U ∪ V ∪ M.sites)ᶜ Z') : letI T := Y.space ⊓ E.space ⊓ M.space; T ⊓ (chain Y E M N ⊔ Z ⊔ Z') = T ⊓ (chain Y E M N ⊔ Z) ⊔ T ⊓ Z' :=
  have ⟨_, a, b, c, o, r, k⟩ := exists_factors y e d m
  ((a.inf b).inf c (((k (.inl rfl)).1.sup (r.sup (((k (.inr n)).2 _).sup ((k (.inl rfl)).2 _)))).sup (o z))).2 (o z')

variable (Y E M) in
def merged (T : Star J k) (α : Cell G) (s : Finset J) : Obj Ω := .of (Y.space ⊓ E.space ⊓ M.space) (chain Y E M (T.frame none) ⊔ T.rel α s)

abbrev Family.part (A : Star (K ⊕ D) k) (e : J ↪ K) : Star J k := A.comap (Option.map (.inl <| e ·)) (Option.map_injective (Sum.inl_injective.comp e.injective))

theorem Family.rel_part (A : Star (K ⊕ D) k) (e : J ↪ K) (s) : (A.part e).rel α s = A.rel α (s.map (e.trans .inl)) :=
  eq_of_forall_ge_iff fun _ => by simp only [rel_le_iff, forall_mem_map]; rfl

variable (k K D) in
structure Ribs (w : ℝ) where
  (A B : Star (K ⊕ D) k)
  M : ℕ → Frame Ω G P
  (U V Z : Set Site)
  (u v : ℝ)
  countable : V.Countable
  pos : 0 < u ∧ 0 < v
  root (a : Fin 2) : w ≤ (A.frame none).width a ∧ 2 ⊔ w ≤ (B.frame none).width a
  leaf (j : K ⊕ D) : ((A.frame j).width = fun _ => 2 * w) ∧ ((B.frame j).width = fun _ => 2 * w) ∧ (A.frame j).unit = u ∧ (B.frame j).unit = v
  frame (m : ℕ) : M m ∈ k.frames ∧ (M m).sites ⊆ Z ∧ ∀ a, w ≤ (M m).width a
  far : Disjoint U A.sites ∧ Disjoint (U ∪ A.sites) V ∧ Disjoint (U ∪ A.sites ∪ V) Z ∧ Disjoint (U ∪ A.sites ∪ V ∪ Z) B.sites

variable (k F K D) in
structure StarPairWithBundles (w : ℝ) extends Ribs K D k w where
  Y : Sheaf Ω G P Unit
  E : Sheaf Ω G P Bool
  liesY : Y.LiesOn U
  liesE : E.LiesOn V
  isOver : Y.IsOver F ∧ E.IsOver k
  splits : SplitsAt F Y w ∧ SplitsAt k E w
  le : k.GroundFieldLe F
  rel_le : E.rel ≤ E.space

namespace StarPairWithBundles
variable {w ε : ℝ} (W : StarPairWithBundles K D k F w)

def ρ : Ω.Sub Unit := W.E.space ⊓ marks (cond · W.B W.A) W.E none
def base (α : Cell G) (s t : Finset (K ⊕ D)) : Obj Ω := .of W.Y.space (stalk W.Y (W.A.frame none) ⊔ W.A.rel α s) * .of W.E.space (W.B.rel α t)

theorem base_rel (s t) : letI T := W.Y.space ⊓ W.E.space; letI Z := chain W.Y W.E (W.A.frame none) (W.B.frame none) ⊔ W.B.rel α t ⊔ W.A.rel α s
    T ⊓ (W.B.rel α t ⊔ W.A.rel α s) ≤ (W.base α s t).rel ∧ (W.base α s t).mod W.ρ = .of T Z ∧ ∀ X, On (W.U ∪ W.V ∪ W.Z)ᶜ X → T ⊓ (Z ⊔ X) = T ⊓ Z ⊔ T ⊓ X := by
  have ⟨d₁, d₂, d₃, d₄⟩ := W.far; have l := (W.frame 0).2.1
  obtain ⟨T, y, e, -, o, r, k⟩ := exists_factors (M := W.M 0) W.liesY W.liesE (by sites) (by sites)
  have a := o (Z := W.A.rel α s) (by sites [W.A.on_rel' α s]); have b := o (Z := W.B.rel α t) (by sites [W.B.on_rel' α t])
  have ⟨p, q⟩ := k (N := W.A.frame none) (.inr (by sites [W.A.frame_subset none]))
  have m := r.sup (((k (N := W.B.frame none) (.inr (by sites [W.B.frame_subset none]))).2 true).sup (q false))
  have rel : (W.base α s t).rel = W.Y.space ⊓ W.E.space ⊓ (stalk W.Y (W.A.frame none) ⊔ W.A.rel α s ⊔ W.B.rel α t) := by
    rw [(y.inf e (p.sup a)).2 b, inf_right_comm, inf_assoc _ W.E.space]; rfl
  refine ⟨rel ▸ inf_le_inf_left _ (by clear * -; order), Obj.ext rfl ?_, fun X x => (y.inf e (((p.sup m).sup b).sup a)).2 (o (by sites))⟩
  change _ ⊔ W.Y.space ⊓ W.E.space ⊓ _ = W.Y.space ⊓ W.E.space ⊓ _
  simp only [rel, ρ, marks, Fintype.univ_bool, sup_insert, sup_singleton, Bool.cond_true, Bool.cond_false]
  rw [← inf_assoc _ W.E.space, inf_right_idem, ← (y.inf e ((p.sup a).sup b)).2 m, chain]; congr 1; ac_rfl

theorem thin_merge (s t : Finset (K ⊕ D)) (e : 0 < ε) : ∀ᶠ α in G.thin, ∀ m (Q U : Set Site) (R : Obj Ω) X, (W.M m).width = W.A.width s → Q.Countable →
    W.U ∪ W.A.sites ∪ W.V ∪ W.Z ⊆ U → U ∪ W.B.sites ⊆ Q → On Qᶜ R.top → On Uᶜ R.rel → On Qᶜ X → X ≤ R.rel →
      |((W.base α s t).mod W.ρ * R).dim / W.A.unit α s - (merged W.Y W.E (W.M m) W.B α t * R).dim / (W.M m).unit| ≤ ε * (exc ⊤ (W.B.rel α t) * exc R.top X) := by
  have ⟨d₁, d₂, d₃, d₄⟩ := W.far; have y := W.liesY.frame (); have f := W.liesE.frame false
  refine (W.A.merge s (v := fun _ => none) (Z := (cond · (W.Y.frame ()) (W.E.frame false))) (ψ := (cond · (W.Y.cell ()) (W.E.cell false)))
    (Bool.rec ⟨by simp, by simp only [cond]; sites, (W.splits.2.fits _).1, (W.splits.2.fits _).2.trans (W.root · |>.1)⟩
      ⟨by simp, by simp only [cond]; sites, (W.splits.1.fits _).1, (W.splits.1.fits _).2.trans (W.root · |>.1)⟩) e).mono fun α h m Q U R X wM c sU sQ top rel x le => ?_
  obtain ⟨ζ, ξ, l, oζ, oξ, size, eq⟩ := exists_corank c (Set.subset_union_left.trans sQ) top rel x le
  have ⟨mM, sM, _⟩ := W.frame m; have oY := W.liesY.space; have oE := W.liesE.space; have oB := W.B.on_rel' α t; have sB := W.B.frame_subset none
  have ch {M : Frame Ω G P} (l : M.sites ⊆ Q) := on_chain (N := W.B.frame none) (W.liesY.mono (by sites)) (W.liesE.mono (by sites)) l (by sites)
  replace h := h (W.M m) (k.subset mM) wM (Bool.rec (by simp only [cond]; sites) (by simp only [cond]; sites)) (W.Y.space ⊓ W.E.space)
    (W.Y.space ⊓ W.Y.rel ⊔ W.E.space ⊓ W.E.rel ⊔ (W.B.frame none).D (W.E.frame true) (W.E.cell true) ⊔ (W.B.rel α t ⊔ ζ)) (W.B.rel α t ⊔ ξ) (by sites)
    (by sites [W.liesY.rel, W.liesE.rel, on_D (ψ := W.E.cell true) (sB.trans Set.subset_union_left) ((W.liesE.frame true).trans Set.subset_union_right)])
    (by simp only [Bool.apply_cond Frame.sites, ← Set.union_eq_iUnion]; sites) (le_sup_of_le_right (sup_le_sup_left l _))
  rw [← size, ← Minors.Modules.excess_inf_sup_eq_mul₆ (Class.top _) oB (Class.top _) oξ (by sites), inf_idem, (W.base_rel s t).2.1, Obj.dim_of_mul ((W.base_rel s t).2.2 _ (by sites)), merged,
    Obj.dim_of_mul (inf_chain W.liesY W.liesE (by sites) (by sites) (by sites) (by sites) (by sites)),
    eq (by sites) (by sites [ch ((W.A.frame_subset none).trans (by sites)), W.A.on_rel' α s]), eq (by sites [(W.M m).on_space]) (by sites [ch (sM.trans (by sites))])]
  convert h using 4 <;> simp only [chain, stalk, Fintype.univ_bool, sup_insert, sup_singleton, Bool.cond_true, Bool.cond_false] <;> ac_rfl

theorem merged_mem {t m} (f : ∀ v, S.Fits (W.B.frame v) α) : (merged W.Y W.E (W.M m) W.B α t).In F.const.toClass := by
  have ⟨d₁, d₂, d₃, d₄⟩ := W.far; have ⟨mM, sM, wM⟩ := W.frame m
  have y := W.Y.const_space W.isOver.1.mem; have e := W.le.const (W.E.const_space W.isOver.2.mem)
  have D {T Z : Frame Ω G P} {ψ} (t : T ∈ k.frames) (z : Z ∈ F.frames) (l : ∀ a, w ≤ T.width a) (f : S.Fits Z ψ ∧ S.bound • ψ.peak ≤ fun _ => w) (d) :=
    F.const_D (W.le.frames t) z d ⟨k.subset t, f.1.small, f.2.trans l⟩ f.1
  exact .of (Class.inf _ (Class.inf _ y e) (W.le.const (k.const_space mM))) (Class.sup _ (Class.sup _
    (Class.sup _ (Class.inf _ y W.isOver.1.const) (D mM (W.isOver.1.mem _) wM (W.splits.1.fits _) (by sites [W.liesY.frame ()])))
    (Class.sup _ (Class.inf _ e (W.le.const W.isOver.2.const)) (Class.sup _ (D (W.B.mem _) (W.le.frames (W.isOver.2.mem _)) (fun a => le_sup_right.trans (W.root a).2) (W.splits.2.fits _)
      (by sites [W.liesE.frame true, W.B.frame_subset none])) (D mM (W.le.frames (W.isOver.2.mem _)) wM (W.splits.2.fits _) (by sites [W.liesE.frame false])))))
    (W.le.const (Class.sup _ (Class.finsetSup _ fun j _ => k.const_D (W.B.mem _) (W.B.mem _) (W.B.tuple.disjoint (Option.some_ne_none j).symm) (f _) (f _))
      (Class.finsetSup _ fun _ _ => W.B.const _))))

variable {h s : ℕ} {π : LetterRoles (Letter h s)} {c B' : ℝ}

set_option maxHeartbeats 1600000 in
theorem thin_ready (std : π.Standard) (dim : π.d = 2 * G.m) (many : 2 * π.d + h * s ≤ Fintype.card K) (pick : Fin h × Fin s ↪ K) {p : Fin (π.d + 1) → Finset D}
    (width : ∀ (b : Fin (π.d + 1)) (t : Finset K) m, #t + b.1 + 1 = h * s + m → (W.M m).width = W.A.width (t.disjSum (p b))) (vol : G.vol (W.M 0).width ≤ c)
    (bound : ∀ t, 2 * G.vol ((W.B.part pick).width t) ≤ B') {N} (big : h * s < N) (e0 : 0 < ε) : ∀ᶠ α in G.thin,
      ∀ (x : Sections (W.B.part pick).leaves (fun _ => W.B.frame none) α W.v (α.area ^ N)) {X rest 𝔽 𝕟 B η n δ}
        (σ : Sample h s π.d X rest (W.A.zone <| some <| .inl ·) k.const 𝔽 𝕟 (W.u * α.area) B ε η n) {Q R : Set Site}, σ.pick = pick →
        (∀ b, IsStar (X b) W.A W.Y α (p b) c (W.u * α.area)) → (∀ b S, (X b).rank S ≤ (W.u * α.area) ^ #S * (1 + #S) ^ π.d) →
        F.const ≤ 𝔽 → 1 ≤ n ∧ η ≤ δ ∧ δ ≤ 1 ∧ loss K h s B B' * ε ≤ δ →
        W.U ∪ W.A.zone none ∪ ⋃ j, W.A.zone (some (.inr j)) ⊆ rest → Disjoint σ.all (W.V ∪ W.B.sites) → Disjoint (σ.all ∪ W.V ∪ W.B.sites) (⋃ j, x.spare j) →
        σ.all ∪ W.V ∪ W.Z ∪ W.B.sites \ W.B.zone none ∪ ⋃ j, x.spare j ⊆ Q → Q.Countable → R.Countable → ∃ (T : Set Site) (z : Twin B' σ), T.Countable ∧ Disjoint R T ∧
          (z.priv = Q ∪ T ∧ z.mark = W.B.zone none ∧ z.u = (W.B.frame none).unit ∧ z.X.space = W.E.space ∧ z.X.rel = (W.B.part pick).rel α ∧ z.X.x = x.sub ∧
            z.X.μ = W.v * α.area) ∧ letI t := (toLeft {π.j})ᶜ.map (pick.trans .inl)
          z.Ready δ id (fun m => merged W.Y W.E (W.M m) W.B α t) fun m => c * (W.M m).unit * W.B.unit α t := by
  have ⟨d₁, d₂, d₃, d₄⟩ := W.far; have ⟨u0, v0⟩ := W.pos; have a0 := (W.A.frame none).unit_pos; have b0 := (W.B.frame none).unit_pos
  have c0 := (G.vol_pos (Frame.width_pos _)).trans_le vol; have B0 := (mul_pos two_pos (G.vol_pos (Family.width_pos _ _))).trans_le (bound ∅)
  obtain ⟨θ, θ0, tiny⟩ := exists_le_all (f := fun x : Finset (K ⊕ D) × Finset (Fin h × Fin s) =>
    ε * (c * (W.A.frame none).unit * W.u ^ #x.1 * ((W.B.frame none).unit * W.v ^ #x.2))) fun _ => by positivity
  set t := (toLeft {π.j})ᶜ.map (pick.trans (.inl : K ↪ K ⊕ D))
  filter_upwards [Cell.thin_ne_zero, eventually_all.2 fun v => S.thin_fits (k.subset (W.B.mem v)),
    (W.B.part pick).thin_star (fun a => le_sup_left.trans (W.root a).2) (fun _ => (W.leaf _).2.2.2) v0 (N := N) (by simpa) (mul_pos e0 b0),
    W.splits.2.thin_formulas (A := (cond · W.B W.A)) (by rintro (_ | _) (_ | _) n <;> first | cases n rfl | (simp only [cond]; sites)) ⟨le_rfl, .rfl⟩ W.liesE W.countable
      (Bool.rec (by simp only [cond]; sites) (by simp only [cond]; sites)) (Bool.rec (W.root · |>.1) (fun a => le_sup_right.trans (W.root a).2)) (Bool.rec (W.leaf · |>.1) (W.leaf · |>.2.1)) θ0,
    eventually_all.2 fun s => W.thin_merge s t (div_pos (mul_pos e0 c0) B0)] with α ne fits star lift merge x X rest 𝔽 𝕟 B η n δ σ Q R e is rank le num sub d₅ d₆ sQ cQ cR
  have sp (j) := Set.subset_iUnion x.spare j; have rB := W.B.zone_subset none; have area := Cell.area_pos.2 ne
  have far (j) : Disjoint (W.B.zone none) (x.spare j) := d₆.mono (rB.trans Set.subset_union_right) (sp j)
  obtain ⟨-, van, size⟩ := star x far
  replace size (s) := (size s).trans (le_of_eq_of_le (by rw [mul_comm (Frame.unit _), ← mul_assoc]; rfl) (mul_le_mul_of_nonneg_right (bound s) b0.le))
  obtain ⟨T, cT, dT, q, lifts⟩ := lift _ ((cR.union cQ).union W.B.countable_sites)
  have : Nonempty (Word (Letter h s)) := ⟨[], .nil⟩
  obtain ⟨Φ, kΦ, pΦ, oΦ⟩ := exists_packing k.rich (Word (Letter h s)) (((cR.union cQ).union W.B.countable_sites).union cT)
  obtain ⟨T', sT', cT', oΦ'⟩ := On.exists_countable oΦ
  choose kq oq keep lifts using lifts
  replace oq (j : K ⊕ D) : On (W.V ∪ (W.B.zone j ∪ W.A.zone j) ∪ T) (q j).graph := On.mono (oq j) (by
    gcongr; exact Set.iUnion_subset (Bool.rec Set.subset_union_right Set.subset_union_left))
  simp only [Set.union_subset_iff, Set.iUnion_subset_iff] at sub; obtain ⟨⟨r₁, r₂⟩, r₃⟩ := sub
  have r₄ := σ.rest_subset.1.trans (σ.sites_subset _)
  have sA : W.A.sites ⊆ σ.all := Set.iUnion_subset (by rintro (_ | j | j); exacts [r₂.trans r₄, (σ.x_spec j).2.2.2.1.trans (σ.own_subset_all j), (r₃ j).trans r₄])
  have oE := W.liesE.space; have oY := W.liesY.space
  have oR (s) : On W.B.sites ((W.B.part pick).rel α s) := by rw [W.B.rel_part]; exact W.B.on_rel' ..
  have zB (j : K ⊕ D) : W.B.zone j ⊆ W.B.sites \ W.B.zone none := Set.subset_sdiff.2 ⟨W.B.zone_subset _, W.B.disjoint (Option.some_ne_none j)⟩
  have ox (j) : On (W.B.zone (some (.inl (pick j))) ∪ x.spare j) (x.sub j) := x.on_sub j
  have oρ : On (W.V ∪ (W.B.zone none ∪ W.A.zone none)) W.ρ := Class.inf _ (On.inl oE) (on_marks (W.liesE.mono Set.subset_union_left)
    (Bool.rec (fun _ m => .inr (.inr m)) fun _ m => .inr (.inl m)))
  have kR (s) : k.const (W.B.rel α s) := Class.sup _ (Class.finsetSup _ fun j _ => k.const_D (W.B.mem _) (W.B.mem _) (W.B.tuple.disjoint (Option.some_ne_none j).symm)
    (fits _) (fits _)) (Class.finsetSup _ fun _ _ => W.B.const _)
  have base (b S T) : (X b).obj S * .of W.E.space ((W.B.part pick).rel α T) = W.base α (S.disjSum (p b)) (T.map (pick.trans .inl)) := by rw [(is b).obj, W.B.rel_part]; rfl
  clear star lift; subst e; generalize ⋃ j, x.spare j = spare at sp d₆ sQ
  let C : Cube Ω (Fin h × Fin s) :=
    { (W.B.part σ.pick).cube x far (mul_pos v0 area) with
      space := W.E.space, relationsCompatible₂ := fun s => .of_indep (On.indep oE (oR s) (by sites))
      off_space := fun j => show On (W.B.zone (some (.inl (σ.pick j))) ∪ x.spare j)ᶜ _ by sites [zB (.inl (σ.pick j)), sp j] }
  have uB : W.B.unit α t = (W.B.frame none).unit * (W.v * α.area) ^ #(toLeft {π.j})ᶜ := by simp [Family.unit, Family.jets, (W.leaf _).2.2.2, t]
  have small : exc ⊤ (W.B.rel α t) ≤ B' * W.B.unit α t := by
    rw [uB, ← mul_assoc, ← div_le_iff₀ (by positivity)]; simpa only [sup_empty, sup_bot_eq, W.B.rel_part] using size (toLeft {π.j})ᶜ
  have t0 : 0 < W.B.unit α t := by rw [uB]; positivity
  refine ⟨T ∪ T', ⟨W.Y.space, W.ρ, C, (W.B.frame none).unit, Q ∪ (T ∪ T'), W.B.zone none, (q <| .inl <| σ.pick ·), Φ, fun b S => congr($((is b).obj S).top), fun b S => ?_, b0,
    by sites, ⟨show On _ W.E.space by sites, fun j => show On _ (x.sub j) by sites [ox j, zB (.inl (σ.pick j)), sp j]⟩, fun S => On.mono (oR S) (by sites), ?_, ⟨pΦ, kΦ, by sites⟩,
    ⟨by sites, fun j => by sites [σ.own_subset_all j, (σ.x_spec j).2.2.2.2], fun j => show On (W.B.zone (some (.inl (σ.pick j))) ∪ x.spare j)ᶜ _ by sites [zB (.inl (σ.pick j)), sp j]⟩,
    fun j => ?_, fun S => le_trans (div_le_div_of_nonneg_right (excess_mono₃ le_top le_rfl) (pow_pos C.pos _).le) (size S),
    fun S T a b => le_trans (div_le_div_of_nonneg_right (excess_mono₃ le_top le_rfl) (pow_pos C.pos _).le) (van a (dim ▸ b)), fun b j S T m m' => ?_⟩, cT.union cT', by sites,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, std, W.le.const.trans le, many, ⟨e0.le, B0.le, num⟩, rank, ?_, fun b S m R Z e top rel oZ l => ?_⟩
  · have y := W.liesY.mono (r₁.trans (Set.subset_union_left (t := ⋃ j ∈ S, W.A.zone (some (.inl j)))))
    have := (is b).obj S ▸ Obj.In.of y.space (Class.sup _ (stalk_eq (Y := W.Y) W.A ▸ Class.inf _ y.space (on_marks y fun _ => r₂.trans Set.subset_union_left))
      (W.A.on_rel (s := S.disjSum (p b)) α (r₂.trans Set.subset_union_left) (by rintro (j | j) m _ x; exacts [.inr (Set.mem_biUnion (inl_mem_disjSum.1 m) x), .inl (r₃ j x)])))
    exact ⟨this.1, this.2⟩
  · exact List.forall_mem_cons.2 ⟨⟨W.E.const_space W.isOver.2.mem, fun S => show k.const ((W.B.part σ.pick).rel α S) by rw [W.B.rel_part]; exact kR _, fun j => ⟨x.const j, kq _⟩⟩, List.forall_mem_singleton.2
      ⟨On.indep oE oΦ (by sites), fun S => On.indep (oR S) oΦ (by sites), fun j => ⟨On.indep (ox j) oΦ (by sites [zB (.inl (σ.pick j)), sp j]),
        On.indep (oq _) oΦ (by sites [zB (.inl (σ.pick j)), W.A.zone_subset (some (.inl (σ.pick j)))])⟩⟩⟩
  · have o := oq (.inl (σ.pick j)); have a := zB (.inl (σ.pick j)); have b := W.A.zone_subset (some (.inl (σ.pick j)))
    have k {v} (n : v ≠ some (.inl (σ.pick j))) : W.B.zone v ⊆ W.B.sites \ W.B.zone (some (.inl (σ.pick j))) := Set.subset_sdiff.2 ⟨W.B.zone_subset _, W.B.disjoint n⟩
    exact ⟨by sites, keep _, fun i n => On.indep o (ox i) (by sites [k (v := some (.inl (σ.pick i))) (by simpa), sp i]), fun S n =>
      On.indep o ((W.B.part σ.pick).on_rel α (k (v := none) nofun) fun i m => k (by simpa using ne_of_mem_of_not_mem m n)) (by sites)⟩
  · have ⟨into, fixes⟩ := lifts (.inl (σ.pick j)) (cond · (T.map (σ.pick.trans .inl)) (S.disjSum (p b))) (Bool.rec (inl_mem_disjSum.2 m) (mem_map_of_mem _ m'))
    simp only [rels, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, card_map] at into fixes
    simp only [Fintype.univ_bool, sup_insert, sup_singleton, Bool.cond_true, Bool.cond_false] at into fixes
    have i {n : Type} [Finite n] {Z : Ω.Sub n} (o : On W.Uᶜ Z) := (On.indep_compl oY o).symm
    have iq := i (Z := (q (.inl (σ.pick j))).graph) (by sites [oq (.inl (σ.pick j)), zB (.inl (σ.pick j)), W.A.zone_subset (some (.inl (σ.pick j)))])
    have iE := i (Z := W.E.space) (by sites); have iρ := i (Z := W.ρ) (by sites [W.A.zone_subset none])
    have iZ := iE.inf_left ((i (On.compl (W.B.on_rel' α (T.map (σ.pick.trans .inl))) (by sites))).sup_left (i (On.compl (W.A.on_rel' α (S.disjSum (p b))) d₁)))
    have rel := le_trans (le_of_eq (inf_comm ..)) ((inf_assoc ..).ge.trans (W.base_rel (α := α) (S.disjSum (p b)) (T.map (σ.pick.trans .inl))).1)
    have fin {r} (l : r ≤ θ * α.area ^ (#T + #(S.disjSum (p b)))) :
        r * rk W.Y.space ≤ ε * ((X b).unit * (W.u * α.area) ^ #S * ((W.B.frame none).unit * (W.v * α.area) ^ #T)) := by
      grw [mul_le_mul l (rk_le_one _) (rk_nonneg _) (by positivity), tiny (S.disjSum (p b), T), (is b).unit, card_disjSum]; apply le_of_eq; ring
    dsimp only [C, Family.cube]; rw [base]
    refine ⟨(excess_image_le_mul_rank (inf_comm ..).le ((iρ.sup_inf iZ).trans_le (sup_le (le_sup_of_le_right (le_inf (le_inf inf_le_right (inf_le_left.trans inf_le_left)) inf_le_left))
      (le_sup_of_le_left rel))) (Class.HasMap.add (P := Apart _) .one iq) iE (iρ.sup_left iZ)).trans (fin ((quotRank_le_of_inf_le ?_).trans into)),
      (excess_image_le_mul_rank (le_inf inf_le_right (inf_le_left.trans inf_le_left)) rel iq iρ iZ).trans
        (fin ((quotRank_le_of_inf_le (inf_le_inf_right _ ((Lin.Map.image_mono _ inf_le_left).trans (keep _)))).trans fixes))⟩
    rw [sup_comm W.ρ, inf_sup_assoc_of_le _ (show W.ρ ≤ _ from inf_le_left), sup_comm _ W.ρ]
    exact inf_le_inf_right _ ((Lin.Map.image_add_le ..).trans (by simpa using keep _))
  · have ⟨_, sM, _⟩ := W.frame 0; have oM := (W.M 0).on_space; have oB := W.B.on_rel' α t
    have := on_chain (Q := Q ∪ W.B.zone none) (M := W.M 0) (N := W.B.frame none) (W.liesY.mono (by sites)) (W.liesE.mono (by sites)) (by sites) (by sites [W.B.subset none])
    refine ⟨by have := (W.M 0).unit_pos; positivity, by dsimp only [merged, Obj.of]; sites, by dsimp only [merged, Obj.of]; sites, (W.merged_mem fits).mono le, ?_⟩
    rw [merged, Obj.dim_of]; refine (excess_mono₃ (inf_le_inf_right _ le_top) le_sup_right).trans ?_
    have := (W.M 0).unit_pos; have := rk_nonneg (W.M 0).space
    grw [quotRank_inf_eq_mul_rk (by simp) (by sites), small, Frame.rk_space, vol]; apply le_of_eq; ring
  have key := merge (S.disjSum (p b)) m _ _ R Z (width b S m e) ((cQ.union (cT.union cT')).union (W.B.countable none)) (by dsimp only; sites) (by dsimp only; sites) top rel oZ l
  have uA : (X b).unit * (W.u * α.area) ^ #S = c * W.A.unit α (S.disjSum (p b)) := by simp [(is b).unit, Family.unit, Family.jets, (W.leaf _).2.2.1]; ring
  have := exc_nonneg R.top Z
  dsimp only [C, Family.cube, id]
  grw [base, uA, ← uB, mul_comm c, mul_comm c, mul_assoc, mul_assoc, ← div_div, ← div_div _ (W.M m).unit, ← sub_div, abs_div, key, small, abs_of_pos (mul_pos c0 t0)]
  apply le_of_eq; field_simp

end StarPairWithBundles
end SteinbergForms.ModuleWords
