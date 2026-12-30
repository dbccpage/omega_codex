import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.FibreFrames

noncomputable section

namespace SteinbergForms.Lifting.Field
open Finset GaussianFoundations GaussianFoundations.Galois Maass SteinbergForms.Cycle Function
open RankTwoForms (ValuedField)

variable {K Ω : Lin} [Tensor K] [ValuedField K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P I : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {n : ℕ} [NeZero n]
  {U V : Set Site} {j : PartialFieldEmb F.const K} {𝒰 : Ultrafilter I} {x big : ℝ} {e : G → ℝ} {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {A B W Z : K.Sub Unit} {l : List (Ω.Sub Unit)} {M : Tuple Ω G P Unit}

open Classical in
variable (j) in
def diagonals (W : K.Sub Unit) (l : List (Ω.Sub Unit)) : K.Sub Unit := l.toFinset.sup (W ⊓ j ·)

theorem inf_sup_off (z : On U Z) (a : On Uᶜ A) (b : On Uᶜ B) : Z ⊓ (A ⊔ B) = Z ⊓ A ⊔ Z ⊓ B := by
  simpa only [inf_comm Z] using Indep.sup_inf (On.indep a z disjoint_compl_left) (On.indep b z disjoint_compl_left)

theorem on_diagonals (w : On U W) (o : ∀ x ∈ l, On U (j x)) : On U (diagonals j W l) :=
  sup_induction (Class.bot _) (fun _ a _ => Class.sup _ a) fun x m => Class.inf _ w (o x (by simpa using m))

theorem inf_diagonals (z : On U Z) (w : On Uᶜ W) (o : ∀ x ∈ l, On Uᶜ (j x)) : Z ⊓ diagonals j W l = diagonals j (Z ⊓ W) l := by
  rw [inf_comm, diagonals, Factors.sup_inf_indep _ (fun x m => Class.inf _ w (o x (by simpa using m))) z disjoint_compl_left]
  exact sup_congr rfl fun _ _ => by ac_rfl

def box (X : K.Sub α) (Y : K.Sub β) : K.Sub (α × β) := (univ.inf fun q => X.comap (.pull (·, q))) ⊓ univ.inf fun p => Y.comap (.pull (p, ·))

theorem mem_box {X : K.Sub α} {Y : K.Sub β} {v} : v ∈ box X Y ↔ (∀ q, (fun p => v (p, q)) ∈ X) ∧ ∀ p, (fun q => v (p, q)) ∈ Y := by simp [box, comp_def]

theorem on_box {X : K.Sub α} {Y : K.Sub β} (o : On U X) (p : On U Y) : On U (box X Y) :=
  Class.inf _ (Class.finsetInf _ fun _ _ => Class.comap _ o) (Class.finsetInf _ fun _ _ => Class.comap _ p)

theorem pure_mem_hom {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Nets (Fin 2) n} {a b} {s : ∀ c, (A c).B} (h : ∀ c, s c ∈ (A c).hom (curry a c) (curry b c)) :
    Nets.pi.pure A s ∈ (Nets.pi A).hom a b := by
  by_cases! z : ∃ c, s c = 0; exact z.elim fun c z => (show Nets.pi.pure A s = 0 from (PiTensorProduct.tprod ℚ).map_coord_zero c z) ▸ zero_mem _
  choose d e m using fun c => (Forms.hom_cases (h c)).resolve_left (z c)
  exact Forms.mem_hom (Nets.pi.pure_mem (A := A) (a := uncurry d) m) (funext fun p => by simpa [eq_comm] using! congrFun (e p.1) p.2)

@[elab_as_elim] theorem induction_pure {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Nets (Fin 2) n} {p : (Nets.pi A).B → Prop} {a b s} (i : ι)
    (m : s ∈ (Nets.pi A).hom a b) (zero : p 0) (add : ∀ s t, s ∈ (Nets.pi A).hom a b → t ∈ (Nets.pi A).hom a b → p s → p t → p (s + t))
    (pure : ∀ s, (∀ i, s i ∈ (A i).hom (curry a i) (curry b i)) → p (Nets.pi.pure A s)) : p s := by
  obtain rfl | ⟨d, rfl, h⟩ := Forms.hom_cases m; exact zero
  suffices ∀ c : ℚ, p (c • s) from one_smul ℚ s ▸ this 1
  refine Submodule.span_induction (p := fun s _ => ∀ c : ℚ, p (c • s)) (s := Nets.pi.pure A '' Nets.tuples A d) ?_ (fun c => by rwa [smul_zero])
    (fun s t x y h k c => smul_add c s t ▸ add _ _ (Submodule.smul_mem _ c (Forms.mem_hom x)) (Submodule.smul_mem _ c (Forms.mem_hom y)) (h c) (k c))
      (fun c s _ h e => mul_smul e c s ▸ h _) h
  rintro _ ⟨s, h, rfl⟩ c
  rw [← update_eq_self i s]
  exact (congrArg p ((PiTensorProduct.tprod ℚ).map_update_smul s i c (s i))).mp (pure _ ((forall_update_iff s fun i s => s ∈ (A i).hom _ _).2
    ⟨Submodule.smul_mem _ c (Forms.mem_hom (h i)), fun i _ => Forms.mem_hom (h i)⟩))

theorem Factors.mul_bool (R : Factors n K Bool) (u) : R.mul u = (u true).1 * (u false).1 := by
  rw [← R.mul_single true, ← R.mul_single false, ← map_mul]; congr 1; funext c; cases c <;> simp

namespace Packing
open IntegralOperators
variable (A : Packing K α U) (B : Packing K β V) (d : Disjoint U V)

def prod : Packing K (α × β) (U ∪ V) := ⟨fun p q => A.u p.1 q.1 * B.u p.2 q.2, fun p q r s => by
  rw [(commute_of_disjoint (B.mem ..) (A.mem ..) d.symm).mul_mul_mul_comm, A.mul, B.mul, ite_zero_mul_ite_zero]; simp only [Prod.ext_iff],
    by simp [Fintype.sum_prod_type, ← Finset.mul_sum, A.sum, B.sum], fun _ _ => mul_mem (On.inl (A.mem ..)) (On.inr (B.mem ..))⟩

theorem sub_box {X : K.Sub α} {Y : K.Sub β} (o : On Vᶜ X) (p : On Uᶜ Y) : (A.prod B d).sub (box X Y) = A.sub X ⊓ B.sub Y := by
  rw [← B.sub_pow (A.sub_mem (fun _ _ => On.compl (A.mem ..) d.symm) o), ← A.sub_pow (B.sub_mem (fun _ _ => On.compl (B.mem ..) d) p)]
  ext v
  simp only [Lin.Sub.mem_inf, mem_sub, Lin.Sub.mem_pow, mem_box, forall_and, Prod.forall, prod]
  refine and_congr ⟨fun h y q x => h x y q, fun h x y q => h y q x⟩ ?_
  simp only [(commute_of_disjoint (A.mem ..) (B.mem ..) d).eq]; exact forall_congr' fun _ => forall_comm

end Packing

namespace Frames
variable (X : Frames K n)

def mix (rel : ∀ a, K.Sub (Fin (X.dim a))) (A B : K.Sub Unit) (a) : K.Sub (Fin (X.dim a)) := X.frame a ⊓ A.pow _ ⊔ rel a ⊓ B.pow _

def IsRegular (Q : ∀ a, K.Sub (Fin (X.dim a))) : Prop := ∃ s : X.rep.Stable Q, ∀ W, Piece.defect ⟨X.adic, s⟩ W = 0

def Tends (l : Filter I) (Q : I → ∀ a, K.Sub (Fin (X.dim a))) (x : ℝ) : Prop := ∃ s : ∀ i, X.rep.Stable (Q i), Piece.Tends X.cut.number l (fun i => ⟨X.adic, s i⟩) x

variable (j U) in
structure Path where
  stop : Stop Ω G P Unit
  path : List (Stop Ω G P Unit)
  rel (a : Fin 2 → ℕ) : K.Sub (Fin (X.dim a))
  size : ℝ
  countable : U.Countable
  nonempty : X.sites.Nonempty
  subset : X.sites ⊆ U
  isPath : IsPath F size U (stop :: path)
  long : max n (2 * G.m) < path.length
  lies (a) : On (X.sites ∪ stop.sites) (rel a)
  le (a) : rel a ≤ X.frame a ⊓ (j stop.space).pow _
  ranks (a) : ∃ (T : Stop Ω G P Unit) (v c : ℝ), T.IsSlim F v ∧ T.sites ⊆ U ∧ ∀ A B, On Uᶜ A → On Uᶜ B →
    rk (X.mix rel A B a) = c * rk (j T.space ⊓ A ⊔ j (T.edgeDiagonal stop.toTuple id 1) ⊓ B)
  regular : X.IsRegular X.frame
  short : ∀ k ≤ n, letI W := j (spaces (stop :: path.take k)); X.IsRegular (X.mix rel (diagonals j W (edges stop (path.take k))) W)

variable {X}

abbrev Path.sites (p : X.Path U j) : Set Site := sitesOf (p.stop :: p.path)

variable (𝒰) in
def Path.Meets (p : X.Path U j) {N : Lin} (y : Cyc N F) (Y : I → K.Sub Unit) (M : Tuple Ω G P Unit) (g : G) (x : ℝ) : Prop :=
  letI W := j (spaces (p.stop :: p.path)) ⊓ (j M.space ⊓ j y.frame.space)
  ∃ a b, X.Tends 𝒰 (fun _ : I => X.mix p.rel W ⊥) a ∧ X.Tends 𝒰 (fun i =>
    X.mix p.rel (W ⊓ ((y.at' (Y i)).term j).null j ((M.frame ()).translate g⁻¹) ⊔ diagonals j W (links p.stop p.path M 1)) W) b ∧ M.unit * (y.frame.unit * x) = a - b

variable (𝒰 e) in
abbrev Path.One (big : ℝ) (p : X.Path U j) {N : Lin} (y : Cyc N F) (Y : I → K.Sub Unit) : ℝ → Prop := Extrapolates F e (max big ‖y.frame.width‖) (p.Meets 𝒰 y Y)

structure Box (X : Bool → Frames K n) where
  rep : Lifting.Rep K (Scheme.prod (X · |>.Y)).degrees fun d => Fin ((X true).dim (curry d true)) × Fin ((X false).dim (curry d false))
  adic : rep.IsAdic (Scheme.parts (X · |>.cut))
  act_pure {a b : Bool × Fin 2 → ℕ} {s : ∀ c, (X c).Y.B} : (∀ c, s c ∈ (X c).Y.nets.hom (curry a c) (curry b c)) → ∀ v p q,
    rep.act a b (Nets.pi.pure (X · |>.Y.nets) s) v (p, q) =
      (X true).rep.act (curry a true) _ (s true) (fun p => (X false).rep.act (curry a false) _ (s false) (fun q => v (p, q)) q) p

def Box.Tends {X : Bool → Frames K n} (R : Box X) (l : Filter I)
    (Q : ∀ d : Bool × Fin 2 → ℕ, K.Sub (Fin ((X true).dim (curry d true)) × Fin ((X false).dim (curry d false)))) (x : ℝ) : Prop :=
  ∃ s : R.rep.Stable Q, Piece.Tends (Scheme.number (X · |>.cut)) l (fun _ => ⟨R.adic, s⟩) x

variable (𝒰) in
def Box.Pairs {X : Bool → Frames K n} (R : Box X) (p : (X true).Path U j) (q : (X false).Path V j) (M : Tuple Ω G P Unit) (g : G) (x : ℝ) : Prop :=
  letI W := j (spaces (p.stop :: p.path)) ⊓ j M.space ⊓ j (spaces (q.stop :: q.path))
  ∃ a b, R.Tends (𝒰 : Filter I) (fun _ => box ((X true).frame _) ((X false).frame _) ⊓ W.pow _) a ∧ R.Tends (𝒰 : Filter I) (fun _ =>
    box ((X true).frame _) ((X false).frame _) ⊓ (diagonals j W (links p.stop p.path M 1 ++ links q.stop q.path M g)).pow _ ⊔
      (box (p.rel _) ((X false).frame _) ⊓ W.pow _ ⊔ box ((X true).frame _) (q.rel _) ⊓ W.pow _)) b ∧ M.unit * x = a - b

variable (𝒰 e) in
abbrev Box.Two (big : ℝ) {X : Bool → Frames K n} (R : Box X) (p : (X true).Path U j) (q : (X false).Path V j) : ℝ → Prop := Extrapolates F e big (R.Pairs 𝒰 p q)

theorem on_frame (a) : On X.sites (X.frame a) := Class.HasMap.image (X.lies (X.one_mem a)) (Class.top _)

namespace Units
variable (u : X.Units) (q : ℚ →+* IntegralOperators K)

abbrev one : Factors n K Unit := ⟨fun _ => u.factor, Subsingleton.pairwise, ⟨q⟩⟩

theorem packs : ∃ e, Packs (single X.rep) (u.one q).action (fun _ => u.get _) e := by
  let e a : (u.one q).coords a ≃ Fin (X.dim (curry a ())) :=
    ⟨fun x => ⟨x.1 (), Finset.mem_range.1 (Fintype.mem_piFinset.1 x.2 ())⟩, fun x => ⟨fun _ => x, Fintype.mem_piFinset.2 fun _ => Finset.mem_range.2 x.2⟩, fun _ => rfl, fun _ => rfl⟩
  refine ⟨e, fun a b s m w => funext fun y => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ t, Nets.pi.single (fun _ => X.Y.nets) () t = s := PiTensorProduct.induction_on s (fun c s => ⟨c • s (), map_smul ..⟩)
    fun _ _ ⟨s, a⟩ ⟨t, b⟩ => ⟨s + t, (map_add ..).trans congr($a + $b)⟩
  replace m := unit_single s ▸ unit_mem m
  change _ = (u.get _).swap (X.rep.act _ _ ((Nets.pi.unit X.Y.nets).φ _) _) _
  erw [unit_single]
  rw [← X.matMap_mat m, ← Packing.matMap_entry, matMap_apply, matMap_apply, ← (e a).sum_comp]; simp only [← act_eq]
  exact sum_congr rfl fun x _ => congrArg (IntegralOperators.val · _ ()) (((u.one q).entry_pure (a := a) (b := b) (x := x) (y := y) fun _ => s).trans ((u.one q).mul_single () _))

end Units

theorem _root_.SteinbergForms.Lifting.Field.Packs.stable' {κ : Type} [Fintype κ] [DecidableEq κ] {A : Nets κ n} {σ τ : (κ → ℕ) → Type} [∀ a, Fintype (σ a)] [∀ a, DecidableEq (σ a)]
    [∀ a, Fintype (τ a)] {R : Lifting.Rep K A.degrees σ} {ρ : Action A.degrees τ (IntegralOperators K)} {u : ∀ a, Packing K (σ a) U} {e} (h : Packs R ρ u e) {X : ∀ a, K.Sub (σ a)}
    (o : ∀ a, On Uᶜ (X a)) (one : ∀ a, ∀ v ∈ X a, R.act a a 1 v = v) (s : ρ.Stable fun a => (u a).sub (X a)) : R.Stable X := by
  refine Rep.stable_iff.2 ⟨fun a b t m => Lin.Map.image_le_iff.2 fun v k => Lin.Map.mem_preimage.2 (((u b).mem_iff (o b)).2 (Lin.Sub.mem_pow.2
    ((e b).surjective.forall.2 fun y => ?_))), fun a v m => by simp [one a v m]⟩
  have := congrFun (h a b t m ((u a).swap v)) y
  simp only [Packing.swap_swap, comp_apply, matMap_apply] at this
  simp only [← this, ← Finset.sum_fn]
  exact sum_mem fun x _ => s m x y (Lin.Map.mem_image.2 ⟨_, Lin.Sub.mem_pow.1 (((u a).mem_iff (o a)).1 k) _, rfl⟩)

theorem act_one {a v} (m : v ∈ X.frame a) : X.rep.act a a 1 v = v := by
  obtain ⟨v, -, rfl⟩ := Lin.Map.mem_image.1 m
  rw [← Lin.Map.comp_apply, ← X.rep.act_mul (X.one_mem a) (X.one_mem a), one_mul]

namespace Units
variable (u : X.Units) (q : ℚ →+* IntegralOperators K)

theorem tends {Q : I → ∀ a, K.Sub (Fin (X.dim a))} {P} (h : (u.one q).action.HasPart (Scheme.number (u.one q).cuts) (𝒰 : Filter I) P x)
    (k : ∀ i d, (On u.sitesᶜ (Q i (curry d ())) ∧ Q i (curry d ()) ≤ X.frame _) ∧ (u.get _).sub (Q i (curry d ())) = P i d) : X.Tends 𝒰 Q x := by
  obtain ⟨e, p⟩ := u.packs q
  obtain rfl := funext₂ (k · · |>.2)
  have s i := p.stable' (k i · |>.1.1) (fun d v m => by simpa only [map_one] using act_one ((k i d).1.2 m)) (h.1 i)
  have t i : X.rep.Stable (Q i) := Rep.stable_iff.2 ⟨fun a b t m => by
    rw [← unit_single (i := ()) t]
    exact (Rep.stable_iff.1 (s i)).1 (a ·.2) (b ·.2) (Nets.pi.single (fun _ => X.Y.nets) () t) (pure_mem_hom (A := fun _ => X.Y.nets) (s := fun _ => t) fun _ => m),
    fun a v m => by simp [act_one (X := X) (a := a) ((k i (a ·.2)).1.2 m)]⟩
  exact ⟨t, (tends_single X.adic t).1 ((p.hasPart_iff q (u.one q).small (adic_single X.adic) s (k · · |>.1.1)).1 h)⟩

theorem has {Q} (r : X.IsRegular Q) (o : ∀ a, On u.sitesᶜ (Q a)) : ∃ x, (u.one q).Has (𝒰 : Filter I) (fun _ d => (u.get _).sub (Q (curry d ()))) x := by
  obtain ⟨⟨e, p⟩, s, z⟩ := And.intro (u.packs q) r
  exact Factors.exists_has (fun _ _ _ _ _ => u.stable s o _ _) (Factors.beyond_zero.2 ((p.hasPart_iff q (u.one q).small (adic_single X.adic) (fun _ => stable_single s)
    fun _ _ => o _).2 ((tends_single X.adic fun _ => s).2 ⟨fun W => z W ▸ tendsto_const_nhds, tendsto_const_nhds⟩)).2.defect)

theorem has_top (r : X.IsRegular X.frame) : ∃ x, (u.one q).Has (𝒰 : Filter I) ⊤ x := by
  obtain ⟨e, p⟩ := u.packs q
  have o a : On u.sitesᶜ (X.frame a) := On.compl (on_frame a) u.off
  obtain ⟨x, h⟩ := u.has (𝒰 := 𝒰) q r o
  have off a p q : X.mat a a 1 p q ∈ onSites K u.sitesᶜ := On.compl (X.mat_mem ..) u.off
  let E (d : Unit × Fin 2 → ℕ) := (u.get (curry d ())).hat (X.mat _ _ 1)
  have one d x y : (u.one q).action.act d d x y 1 = if y = x then E d else 0 := by
    have lt (x : (u.one q).coords d) := Finset.mem_range.1 (Fintype.mem_piFinset.1 x.2 ())
    refine (((u.one q).entry_pure 1).trans ((u.one q).mul_single () _)).trans ((u.act_eq ⟨_, lt x⟩ ⟨_, lt y⟩).trans ((Packing.entry_self _ (off _) ..).trans
      (if_congr ?_ rfl rfl)))
    exact ⟨fun h => Subtype.ext (funext fun _ => congrArg Fin.val h), fun h => h ▸ rfl⟩
  have iso d := (u.get (curry d ())).iso (X := X.frame _) (off _) (off _) fun _ m => by simp only [X.matMap_mat (X.one_mem _), act_one m]
  have mem d v : IntegralOperators.val (E d) v ∈ (u.get _).sub (X.frame (curry d ())) := (Packing.mem_sub _).2 fun x => by
    rw [Packing.unit_hat _ (off _), X.matMap_mat (X.one_mem _)]; exact Lin.Map.mem_image.2 ⟨_, trivial, rfl⟩
  have mul {a b s} (m : s ∈ (u.one q).nets.hom a b) x y : (u.one q).action.act a b x y s * E a = (u.one q).action.act a b x y s := by
    simpa [one] using (u.one q).action.mul_one m x y
  have idem d : E d * E d = E d := by simpa [one] using mul ((u.one q).nets.degrees.one_mem d) ((e d).symm 0) ((e d).symm 0)
  have range d : (IntegralOperators.val (E d)).range = (u.get _).sub (X.frame (curry d ())) := le_antisymm (Lin.Map.image_le_iff.2 fun v _ => Lin.Map.mem_preimage.2 (mem d v))
    fun v m => Lin.Map.mem_image.2 ⟨_, trivial, ((iso d).2 v (Packing.sub_mono _ (fun w m => Lin.Map.mem_image.2 ⟨w, m, X.matMap_mat (X.one_mem _) ▸ act_one m⟩) m)).2⟩
  have k := (Action.has_restrict q (Scheme.isLong_total _) (u.one q).small (h.stable · |>.action) (fun _ => idem) fun _ => range).2 h.out
  refine Factors.exists_has (fun _ => .top) (Factors.beyond_zero.2 fun W => (k.defect W).congr fun i => ?_)
  have top : IntegralOperators.proj (⊤ : K.Sub Unit) = 1 := by simpa using (IntegralOperators.mul_eq_right (a := 1) (IntegralOperators.proj_idem (X := (⊤ : K.Sub Unit)))).2 (by simp)
  simp only [Action.defect, ← Nets.defectOf_ranks]
  refine congrArg _ (funext fun m => ?_)
  rw [Action.ranks_on, Action.ranks_on]
  simp only [((h.stable i).action.cuts_of idem range).act, fun i j => mul (m.mem i j)]
  simp only [show (⊤ : I → Family K Unit) i = ⊤ from rfl, Action.Stable.top.cuts.act]; simp only [Pi.top_apply, top, mul_one]

end Units

namespace Path
variable (p : X.Path U j) (u : X.Units) (q : ℚ →+* IntegralOperators K) (off : Disjoint u.sites p.sites)

abbrev stem : Stem K Ω G P := ⟨p.stop, p.path, fun a => (u.get a).sub (X.frame a), fun a => (u.get a).sub (p.rel a)⟩

theorem rel_le (a) : (p.stem u).rel a ≤ (p.stem u).source a := Packing.sub_mono _ ((p.le a).trans inf_le_left)

include off

theorem rel_off (a) : On u.sitesᶜ (p.rel a) := On.compl (p.lies a) (u.off.union_right (off.mono_right le_sup_left))

theorem fits : (p.stem u).Fits j u.factor p.size :=
  ⟨p.isPath.off ((p.isPath.disjoint.mono_left p.subset).union_left off), p.long, p.nonempty.inl,
    fun a => Packing.sub_mem _ (fun _ _ => On.inr (Packing.mem ..)) (On.inl (on_frame a)),
    fun a => Packing.sub_mem _ (fun _ _ => On.inl (On.inr (Packing.mem ..))) (On.mono (p.lies a) (Set.union_subset_union_left _ le_sup_left)),
    fun a => (Packing.sub_mono _ (p.le a)).trans (by
      rw [Packing.sub_inf, Packing.sub_pow _ (j.on (p.stop.const_space p.isPath.1.mem) (On.compl p.stop.on_space (off.mono_right le_sup_left)))])⟩

theorem sub_mix (x : On (X.sites ∪ u.sites)ᶜ A) (y : On (X.sites ∪ u.sites)ᶜ B) (a) : (On u.sitesᶜ (X.mix p.rel A B a) ∧ X.mix p.rel A B a ≤ X.frame a) ∧
    (u.get a).sub (X.mix p.rel A B a) = (p.stem u).source a ⊓ A ⊔ (p.stem u).rel a ⊓ B := by
  replace x : On u.sitesᶜ A := On.mono x (by simp)
  replace y : On u.sitesᶜ B := On.mono y (by simp)
  have s := Class.inf _ (On.compl (on_frame a) u.off) (Class.pow _ x)
  have t := Class.inf _ (p.rel_off u off a) (Class.pow _ y)
  exact ⟨⟨Class.sup _ s t, sup_le inf_le_left (inf_le_of_left_le ((p.le a).trans inf_le_left))⟩, by
    rw [mix, Packing.sub_sup _ s t, Packing.sub_inf, Packing.sub_inf, Packing.sub_pow _ x, Packing.sub_pow _ y]⟩

theorem isTwig {κ} (c : κ) : ((p.stem u).put I c).IsTwig j (U ∪ u.sites) p.size :=
  have l := Set.union_subset_union_left u.sites p.subset
  ⟨p.countable.union u.countable, p.isPath.off (p.isPath.disjoint.union_left off), fun _ _ => On.mono ((p.fits u off).source _) l,
    fun _ _ => On.mono ((p.fits u off).rel _) (Set.union_subset_union_left _ l), fun _ _ => p.rel_le u _, fun d =>
      let ⟨T, v, r, s, sub, h⟩ := p.ranks (curry d c)
      ⟨T, v, r / X.dim (curry d c), s, sub.trans le_sup_left, fun _ A B a b => by
        obtain ⟨⟨o, -⟩, e⟩ := p.sub_mix u off (On.mono a (Set.compl_subset_compl.2 l)) (On.mono b (Set.compl_subset_compl.2 l)) (curry d c)
        dsimp only [Arm.put, Arm.map]
        rw [div_mul_eq_mul_div, ← h A B (On.mono a (by simp)) (On.mono b (by simp)), ← (u.get _).rk_sub o, e]; simp [NeZero.ne]⟩⟩

omit off in
theorem on_links (m : Cyc.Wide F (M.frame ()) 1 (V ∪ p.sites)) (d : Disjoint V p.sites) :
    On Vᶜ (j (spaces (p.stop :: p.path))) ∧ On Vᶜ (j M.space) ∧ ∀ g, ∀ x ∈ links p.stop p.path M g, On Vᶜ (j x) :=
  let s : Arm Ω G P Unit := ⟨p.stop, p.path, (), ()⟩
  have k := sites_unit M ▸ m.off.mono_left le_sup_left
  ⟨j.on (Arm.const_spaces p.isPath) (On.compl (on_spaces _) d), j.on (M.const_space fun _ => m.mem) (On.compl M.on_space k), fun g A a =>
    j.on (s.const_starRelations M g (p.isPath.off (sites_unit M ▸ m.off.symm.mono_right le_sup_right)) (fun _ => m.mem) (fun _ => m.le) A a)
      (On.compl ((s.take_eq_edges_and_drop_on_sites M g (k := 0) (by simp)).2 A a) (d.union_right k))⟩

theorem has : ∀ Q ∈ (p.stem u).regularityTestFamilies n I j, ∃ x, (u.one q).Has (𝒰 : Filter I) Q x := by
  rintro _ ((rfl | rfl) | ⟨k, l, rfl⟩); exact u.has_top q p.regular; exact u.has q p.regular fun a => On.compl (on_frame a) u.off
  have f := p.fits u off
  have path := (isPath_append.1 ((List.take_append_drop (k + 1) (p.stop :: p.path)).symm ▸ f.path)).1
  have w := j.on (Arm.const_spaces path) (On.compl (on_spaces _) path.disjoint)
  obtain ⟨M, m, z, far⟩ := F.exists_tuple (ι := Unit) (u.factor.countable.union (countable_sitesOf (p.stop :: p.path))) (w := 1) fun _ _ => one_pos
  have o A (a : A ∈ edges p.stop (p.path.take k)) := (p.on_links (M := M) ⟨m (), by simp [z], sites_unit M ▸ far⟩ f.path.disjoint).2.2 1 A
    (List.mem_of_mem_take (((p.stem u).take_eq_edges_and_drop_on_sites M 1 (le_trans l ((le_max_left ..).trans p.long.le))).1 ▸ a))
  have e := p.sub_mix u off (on_diagonals w o) w
  convert u.has (𝒰 := 𝒰) q (p.short k l) (e · |>.1.1) using 5
  refine .trans ?_ (e _).2.symm
  rw [inf_diagonals (f.source _) w o, sup_comm]
  simp only [Arm.short, (Arm.sup_marks (M := M) (g := 1) ..).2, Pi.sup_apply, Finset.sup_apply]
  exact congrArg (· ⊔ _) ((inf_right_comm ..).trans (congrArg (· ⊓ _) (inf_eq_right.2 (p.rel_le u _))))

theorem one [IsRich Ω] {N : Lin} {y : Cyc N F} {Y : I → K.Sub Unit} (h : (p.stem u).One 𝒰 j e big (u.one q) (Scheme.number (u.one q).cuts) y Y x)
    (valid : ∀ i, (y.at' (Y i)).Valid V) (c : V.Countable) (d : Disjoint (X.sites ∪ u.sites) V) : p.One 𝒰 e big y Y x := h.mono <| by
  have f := p.fits u off
  obtain ⟨i⟩ := 𝒰.neBot.nonempty
  filter_upwards [eventually_wide 1 (u.factor.countable.union (countable_sitesOf (p.stop :: p.path))), eventually_root y (valid i).fits c] with M m root g x ⟨a, b, s, t, z⟩
  obtain ⟨o₁, o₂, o⟩ := p.on_links m f.path.disjoint
  have w := Class.inf _ o₁ (Class.inf _ o₂ (On.compl (Cyc.on_space (j := j) y.mem) (d.mono_right (valid i).sites)))
  have ξ i := Class.inf _ w (On.compl (((valid i).term (j := j)).on_null (root.translate g⁻¹)) (d.union_right (m.off.mono_left le_sup_left)))
  refine ⟨a, b, u.tends q s fun _ _ => (p.sub_mix u off w (Class.bot _) _).imp_right (·.trans ?_),
    u.tends q t fun i _ => (p.sub_mix u off (Class.sup _ (ξ i) (on_diagonals w (o 1))) w _).imp_right (·.trans ?_), z⟩
  · rw [inf_bot_eq, sup_bot_eq]; exact (inf_assoc ..).symm
  rw [inf_sup_off (f.source _) (ξ i) (on_diagonals w (o 1)), inf_diagonals (f.source _) w (o 1), sup_assoc, sup_comm (diagonals ..), ← inf_eq_right.2 (p.rel_le u _),
    inf_right_comm _ ((p.stem u).rel _), ← inf_assoc, ← inf_assoc _ (j (spaces _))]
  simp only [Arm.ends, sup_insert, (Arm.sup_marks ..).1, Pi.sup_apply, Finset.sup_apply]; rfl

end Path

section
variable {X : Bool → Frames K n} (R : Box X) (u : ∀ c, (X c).Units) (q : ℚ →+* IntegralOperators K) (d : Disjoint (u true).factor.sites (u false).factor.sites)

abbrev both : Factors n K Bool := ⟨(u · |>.factor), fun a b z => by cases a <;> cases b <;> first | exact (z rfl).elim | exact d | exact d.symm, ⟨q⟩⟩

def coords (a) : (both u q d).coords a ≃ Fin ((X true).dim (curry a true)) × Fin ((X false).dim (curry a false)) :=
  ⟨fun x => (⟨x.1 true, Finset.mem_range.1 (Fintype.mem_piFinset.1 x.2 _)⟩, ⟨x.1 false, Finset.mem_range.1 (Fintype.mem_piFinset.1 x.2 _)⟩),
    fun x => ⟨(cond · x.1 x.2), Fintype.mem_piFinset.2 (Bool.forall_bool.2 ⟨Finset.mem_range.2 x.2.2, Finset.mem_range.2 x.1.2⟩)⟩,
      fun _ => Subtype.ext (funext (Bool.forall_bool.2 ⟨rfl, rfl⟩)), fun _ => rfl⟩

theorem packs_pure {a b : Bool × Fin 2 → ℕ} {s : ∀ c, (X c).Y.B} (m : ∀ c, s c ∈ (X c).Y.nets.hom (curry a c) (curry b c)) :
    letI swap (a : Bool × Fin 2 → ℕ) := (((u true).get (curry a true)).prod ((u false).get (curry a false)) (d.mono le_sup_right le_sup_right)).swap
    ∀ w y, matMap ((both u q d).action.act a b · · (Nets.pi.pure (X · |>.Y.nets) s)) (w ∘ coords u q d a) y = swap b (fun z => (X true).rep.act (curry a true) _ (s true)
      (fun p => (X false).rep.act (curry a false) _ (s false) (fun q => swap a w (p, q)) z.2) z.1) (coords u q d b y) := fun w y => by
  have e (v : _ × _ → _) : (fun z : _ × _ => (X true).rep.act (curry a true) (curry b true) (s true)
      (fun p => (X false).rep.act (curry a false) (curry b false) (s false) (fun q => v (p, q)) z.2) z.1) =
      matMap (fun p q => (X true).mat _ _ (s true) p.1 q.1 * (X false).mat _ _ (s false) p.2 q.2) v := by
    ext; simp only [← matMap_mat _ (m _), matMap_apply, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => by rw [← Finset.sum_fn, map_sum, Finset.sum_apply]; rfl
  rw [e, ← Packing.matMap_entry, matMap_apply, matMap_apply, ← (coords u q d a).sum_comp]
  refine sum_congr rfl fun x _ => congrArg (IntegralOperators.val · _ ()) (((both u q d).entry_pure s).trans (.trans (b := (u true).act _ _ (coords u q d a x).1 (coords u q d b y).1 (s true) *
    (u false).act _ _ (coords u q d a x).2 (coords u q d b y).2 (s false)) ((both u q d).mul_bool _) ?_))
  rw [Units.act_eq, Units.act_eq]; unfold Packing.entry
  iterate 2 rw [sum_mul_sum, Fintype.sum_prod_type]; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  have k {x y} o p := commute_of_disjoint (K := K) (a := x) (b := y) o p d.symm
  exact ((k (mul_mem (On.inr (Packing.mem ..)) (On.inl (mat_mem ..))) (On.inr (Packing.mem ..))).symm.mul_mul_mul_comm ..).trans
    (congrArg (· * _) ((k (On.inr (Packing.mem ..)) (On.inl (mat_mem ..))).symm.mul_mul_mul_comm ..))

theorem Box.packs : ∃ e, Packs R.rep (both u q d).action (fun _ => ((u true).get _).prod ((u false).get _) (d.mono le_sup_right le_sup_right)) e := by
  let e := coords u q d
  refine ⟨e, fun a b s m w => ?_⟩
  suffices ∀ c : ℚ, c • s ∈ (both u q d).nets.hom a b ∧ ∀ y, matMap ((both u q d).action.act a b · · (c • s)) (w ∘ e a) y =
    (((u true).get _).prod ((u false).get _) (d.mono le_sup_right le_sup_right)).swap (R.rep.act a b (c • s)
      ((((u true).get _).prod ((u false).get _) (d.mono le_sup_right le_sup_right)).swap w)) (e b y) from funext (one_smul ℚ s ▸ (this 1).2)
  refine (both u q d).induction m (fun c => ?_) (fun s t h k c => ?_) (fun c s h e => mul_smul e c s ▸ h _) fun s m c => ?_
  · simp [show R.rep.act a b 0 = 0 by simpa using R.rep.act_add (a := a) (b := b) (zero_mem _) (zero_mem _)]
  · rw [smul_add]; exact ⟨add_mem (h c).1 (k c).1, fun y => by simp [R.rep.act_add (h c).1 (k c).1, ← (h c).2, ← (k c).2, sum_add_distrib]⟩
  obtain ⟨s, m, eq⟩ : ∃ t : ∀ c, (X c).Y.B, (∀ c, t c ∈ (X c).Y.nets.hom (curry a c) (curry b c)) ∧ c • Nets.pi.pure (X · |>.Y.nets) s = Nets.pi.pure (X · |>.Y.nets) t :=
    ⟨update s true (c • s true), Bool.forall_bool.2 ⟨m false, Submodule.smul_mem _ c (m true)⟩, by
      conv_lhs => rw [← update_eq_self true s]
      exact ((PiTensorProduct.tprod ℚ).map_update_smul ..).symm⟩
  erw [eq]
  refine ⟨pure_mem_hom m, fun y => ?_⟩
  refine (packs_pure u q d m w y).trans (congrArg (Packing.swap _ · _) (funext fun _ => (R.act_pure m ..).symm))

set_option maxHeartbeats 400000 in
theorem Box.two {p : (X true).Path U j} {p' : (X false).Path V j} (off : Disjoint ((u true).factor.sites ∪ (u false).factor.sites) (p.sites ∪ p'.sites))
    (h : Arm.Two 𝒰 j (p.stem (u true)) (p'.stem (u false)) e big (both u q d) (Scheme.number (both u q d).cuts) x) : R.Two 𝒰 e big p p' x := h.mono <| by
  obtain ⟨⟨e, packs⟩, ⟨i⟩⟩ := And.intro (R.packs u q d) 𝒰.neBot.nonempty
  obtain ⟨d₁, d₂⟩ := Set.disjoint_union_right.1 off
  have f := p.fits (u true) (d₁.mono_left (le_sup_right.trans le_sup_left))
  have f' := p'.fits (u false) (d₂.mono_left (le_sup_right.trans le_sup_right))
  have c := (u true).factor.countable.union (u false).factor.countable
  have sub : (u true).sites ∪ (u false).sites ⊆ (u true).factor.sites ∪ (u false).factor.sites := Set.union_subset_union le_sup_right le_sup_right
  let Good (a : Bool × Fin 2 → ℕ) Q P := (On ((u true).sites ∪ (u false).sites)ᶜ Q ∧ Q ≤ box ((X true).frame (curry a true)) ((X false).frame (curry a false))) ∧
    (((u true).get _).prod ((u false).get _) (d.mono le_sup_right le_sup_right)).sub Q = P
  have tends {Q : ∀ d : Bool × Fin 2 → ℕ, K.Sub (Fin ((X true).dim (curry d true)) × Fin ((X false).dim (curry d false)))} {P x}
      (h : (both u q d).action.HasPart (Scheme.number (both u q d).cuts) (𝒰 : Filter I) P x) (k : ∀ i a, Good a (Q a) (P i a)) :
      R.Tends (𝒰 : Filter I) Q x := by
    obtain rfl := funext₂ (k · · |>.2)
    have s := packs.stable' (k i · |>.1.1) (fun a v m => funext fun ⟨x, y⟩ => (R.act_pure (s := 1) (fun c => (X c).one_mem _) v x y).trans (by
      have := mem_box.1 ((k i a).1.2 m); simp only [Pi.one_apply, act_one (this.2 _), act_one (this.1 _)])) (h.1 i)
    exact ⟨s, (packs.hasPart_iff q (both u q d).small R.adic (fun _ => s) (k · · |>.1.1)).1 h⟩
  have sup {a Q Q' P P'} (h : Good a Q P) (k : Good a Q' P') : Good a (Q ⊔ Q') (P ⊔ P') :=
    ⟨⟨Class.sup _ h.1.1 k.1.1, sup_le h.1.2 k.1.2⟩, by rw [Packing.sub_sup _ h.1.1 k.1.1, h.2, k.2]⟩
  have good a {Y Z A} (y : On ((X true).sites ∪ p.stop.sites) Y ∧ Y ≤ (X true).frame _) (z : On ((X false).sites ∪ p'.stop.sites) Z ∧ Z ≤ (X false).frame _)
      (o : On ((u true).factor.sites ∪ (u false).factor.sites)ᶜ A) : Good a (box Y Z ⊓ Lin.Sub.pow _ A) (((u true).get _).sub Y ⊓ ((u false).get _).sub Z ⊓ A) := by
    have s := On.compl y.1 (((u true).off.union_left (d.symm.mono le_sup_right le_sup_left)).union_right (d₁.mono sub le_sup_left))
    have t := On.compl z.1 (((d.mono le_sup_right le_sup_left).union_left (u false).off).union_right (d₂.mono sub le_sup_left))
    replace o := On.mono o (Set.compl_subset_compl.2 sub)
    exact ⟨⟨Class.inf _ (on_box s t) (Class.pow _ o), fun _ m => mem_box.2 ((mem_box.1 m.1).imp (y.2 <| · ·) (z.2 <| · ·))⟩, by
      rw [Packing.sub_inf, Packing.sub_pow _ o, Packing.sub_box _ _ _ (On.mono s (by simp)) (On.mono t (by simp))]⟩
  filter_upwards [eventually_wide 1 (c.union (countable_sitesOf (p.stop :: p.path))), eventually_wide 1 (c.union (countable_sitesOf (p'.stop :: p'.path)))]
    with M m m' g x ⟨a, b, s, t, z⟩
  obtain ⟨⟨o₁, o₂, o⟩, o₃, -, o'⟩ := And.intro (p.on_links m d₁) (p'.on_links m' d₂)
  have w := Class.inf _ (Class.inf _ o₁ o₂) o₃
  replace o := List.forall_mem_append.2 ⟨o 1, o' g⟩
  have frame {c a W} : On ((X c).sites ∪ W) ((X c).frame a) ∧ (X c).frame a ≤ (X c).frame a := ⟨On.inl (on_frame a), le_rfl⟩
  have whole i a : ((p.stem (u true)).put I true).whole ((p'.stem (u false)).put I false) M (steady j) i a = (p.stem (u true)).source (curry a true) ⊓
      (p'.stem (u false)).source (curry a false) ⊓ (j (spaces (p.stop :: p.path)) ⊓ j M.space ⊓ j (spaces (p'.stop :: p'.path))) := by
    simp only [Arm.whole, Arm.top, Pi.inf_apply, steady, Arm.map]; ac_rfl
  refine ⟨a, b, tends s fun i a => whole i a ▸ good a frame frame w, tends t fun i a => (sup (good a frame frame (on_diagonals w o))
    (sup (good a ⟨p.lies _, (p.le _).trans inf_le_left⟩ frame w) (good a frame ⟨p'.lies _, (p'.le _).trans inf_le_left⟩ w))).imp_right (·.trans ?_), z⟩
  have lat {A B C D W E F : K.Sub Unit} (h : C ≤ A) (k : D ≤ B) : E ⊔ F ⊔ (C ⊓ B ⊓ W ⊔ A ⊓ D ⊓ W) = A ⊓ B ⊓ W ⊓ C ⊔ E ⊔ (A ⊓ B ⊓ W ⊓ D ⊔ F) := by
    conv_lhs => rw [← inf_eq_right.2 h, ← inf_eq_right.2 k]
    ac_rfl
  rw [inf_diagonals (Class.inf _ (On.inl (f.source _)) (On.inr (f'.source _))) w o]
  simp only [Arm.null, Arm.both, sup_union, (Arm.sup_marks ..).1, Pi.sup_apply, Finset.sup_apply, Pi.inf_apply, whole, diagonals, List.toFinset_append]
  exact lat (p.rel_le ..) (p'.rel_le ..)

end
end Frames
end SteinbergForms.Lifting.Field
