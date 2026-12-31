import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.FreeComplexes
import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.PathImage
import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.Rescaling

noncomputable section
namespace SteinbergForms.Cycle.Small
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter
open GaussianFoundations.Laurent (Op)
open SteinbergForms.Twigs (mat mat_mul mat_apply op_mul op_sum op_one op_zero op_sub op_add op_neg)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι α β : Type} [MulAction G P] [Fintype ι] [Fintype α] [Fintype β]
  {S : Variety Ω G P} {F : S.Ground} {𝒜 : FormsOn K ι F} {A U V : Set Site} {E E' : 𝒜.Line}
set_option linter.unusedSectionVars false
variable {R : Real 𝒜} {O : Set Site} {Q B : Ω.Sub Unit} {a k : ℕ} {v : ℝ} {M T : Stop Ω G P ι} {l : List (Stop Ω G P ι)} {r : Op K}
open Matrix (diagonal)

structure Reads (A X T N : Ω.Sub α) : Prop where
  le : T ≤ A
  onto : A ≤ X ⊔ T
  iff : ∀ x ∈ T, x ∈ X ↔ x ∈ N

theorem Reads.represents_pi {A X T N : α → Ω.Sub Unit} (h : ∀ i, Reads (A i) (X i) (T i) (N i)) : Reads (directSumSub₄ A) (directSumSub₄ X) (directSumSub₄ T) (directSumSub₄ N) :=
  ⟨piSubspace_mono (h · |>.le), (piSubspace_mono (h · |>.onto)).trans (piSubspace_sup ..).ge, fun _ m => by simp only [mem_piSubspace]; exact forall_congr' fun i => (h i).iff _ (mem_piSubspace.1 m i)⟩

theorem Projects.sub_mem {e X} (p : Projects e X F U) (x) : x - e x ∈ e.ker := by simp [p.fix _ (p.mem x)]
theorem Projects.keeps {e X} (p : Projects e X F U) (o : On Uᶜ Q) {x} : x ∈ Q → e x ∈ Q := Split.apply_mem (On.indep_compl p.on o)

theorem reads {e j Z Z' N N' X W} (p : Projects e Z F U) (q : Projects j Z' F V) (w : On (U ∪ V)ᶜ B) (le : B ≤ W) (a : On Vᶜ Z ∧ On Vᶜ N ∧ N ≤ Z)
    (b : On Uᶜ Z' ∧ On Uᶜ N' ∧ N' ≤ Z') (d : Disjoint U V) (h : ∀ x ∈ B, x ∈ X ↔ x ∈ e.ker ⊓ W ⊔ N ⊔ (j.ker ⊓ W ⊔ N')) :
    Reads B X (B ⊓ Z ⊓ Z') (N ⊓ Z' ⊔ Z ⊓ N') ∧ ∀ x ∈ B, x - e x ∈ X := by
  have be {x} := p.keeps (Q := B) (by sites) (x := x); have bj {x} := q.keeps (Q := B) (by sites) (x := x)
  have one (x) (m : x ∈ B) : x - e x ∈ X := (h _ (sub_mem m (be m))).2 (inl (inl ⟨p.sub_mem x, le (sub_mem m (be m))⟩))
  refine ⟨⟨inf_le_of_left_le inf_le_left, fun x m => mem_sup_iff.2 ⟨e (j x), ⟨⟨be (bj m), p.mem _⟩, p.keeps b.1 (q.mem x)⟩, by
    simpa using add_mem ((h _ (sub_mem m (bj m))).2 (inr (inl ⟨q.sub_mem x, le (sub_mem m (bj m))⟩))) (one _ (bj m))⟩, fun x m => (h x m.1.1).trans
    ⟨fun k => ?_, fun k => have ⟨y, i, j⟩ := mem_sup_iff.1 k; mem_sup_iff.2 ⟨y, inr i.2, inr j.1⟩⟩⟩, one⟩
  rw [← p.fix x m.1.2, ← q.fix x m.2]
  refine (mem_preimage (f := e.comp j)).1 (sup_le (α := Ω.Sub Unit) (sup_le ?_ ?_) (sup_le ?_ ?_) k) <;> intro y m <;> rw [mem_preimage, Lin.Map.comp_apply]
  · rw [mem_ker.1 (q.keeps (On.mono (Class.HasMap.preimage p.on (Class.bot _)) d.subset_compl_right) m.1)]; exact zero_mem _
  · rw [p.fix _ (a.2.2 (q.keeps a.2.1 m))]; exact inl ⟨q.keeps a.2.1 m, q.mem y⟩
  · rw [mem_ker.1 m.1, map_zero]; exact zero_mem _
  · rw [q.fix _ (b.2.2 m)]; exact inr ⟨p.mem y, p.keeps b.2.1 m⟩

theorem Real.Mat.off {L : α → 𝒜.Line} {L' : β → 𝒜.Line} {f} (h : R.Mat L L' f) (s : O ⊆ R.U) (a : ∀ j, Disjoint O (𝒜.sites (L j))) (b : ∀ i, Disjoint O (𝒜.sites (L' i)))
    (o : ∀ i j, On Oᶜ (f i j).graph) : F.const (R.map L L' f).graph ∧ On Oᶜ (R.map L L' f).graph :=
  Twigs.hasMap_mat (P := Split.zone F.const Oᶜ) fun i j => by
    have f := h.2.2 i j; rw [Matrix.of_apply, f.eq]; exact ⟨R.sec.const _ ⟨f.3, f.4⟩, R.sec.off s ((a j).union_right (b i)) _ ⟨f.3, f.4⟩ (o i j)⟩

theorem Pre.null_eq [DecidableEq α] {X : Pre 𝒜 α} : X.null R E a = directSumSub₄ fun i => (R.op (X.line i * E) (X.line' i * E) (X.q a i)).ker := by
  ext; rw [mem_ker, Real.map_diagonal, mem_piSubspace]; simp only [Op.mem_ker, funext_iff, Pi.zero_apply]

namespace Pre.Within
variable [Fact 𝒜.Tied] [DecidableEq α] [DecidableEq β] {X : Pre 𝒜 α} {Z : Pre 𝒜 β} (y : X.Within R U E)
include y

theorem off_map (z : Z.Within R U E) {f} (m : Maps U Z.line X.line f) (s : O ⊆ R.U) (d : Disjoint O (U ∪ 𝒜.sites E)) :
    F.const (R.map (Z.line · * E) (X.line · * E) f).graph ∧ On Oᶜ (R.map (Z.line · * E) (X.line · * E) f).graph :=
  (y.mat z m).off s (fun j => by rw [𝒜.sites_mul]; sites [(z.valid.line j).2]) (fun j => by rw [𝒜.sites_mul]; sites [(y.valid.line j).2]) fun i j => by sites [(m i j).2]

theorem acts : Acts (X.diff R E) (R.space (X.line · * E)) (X.null R E) :=
  ⟨fun _ => (y.d _).mem _, fun {a x} m => mem_ker.2 (((y.d a).map_mul (y.q _) x).trans ((y.q a).ker_le' ((y.d a).mul (y.q _)) (y.valid.ker a) (mem_ker.1 m))),
    fun {a x} _ => mem_ker.2 (by rw [(y.d a).map_mul (y.d _), ((y.d a).mul (y.d _)).map_mul (y.q _), y.valid.square]; simp)⟩

theorem excess_le_rank_mul_scale_mul (q : On O Q) (s : O ⊆ R.U) (d : Disjoint O (U ∪ 𝒜.sites E)) {Z B T : Ω.Sub α} (t : R.space (X.line · * E) ⊓ Q.pow α ≤ X.null R E (a + 1) ⊔ T)
    (z : ∀ x ∈ Z, x ∈ R.space (X.line · * E) ⊓ Q.pow α ∧ X.diff R E a x ∈ X.null R E (a - 1) ∧ ∀ y ∈ T, x - X.diff R E (a + 1) y ∈ X.null R E a → x ∈ B) :
    exc Z B ≤ rk Q * R.sec.scale * X.h E a := by
  have far {L} (h : 𝒜.sites L ⊆ U) : Disjoint O (𝒜.sites (L * E)) := by rw [𝒜.sites_mul]; sites
  have od (a) := (y.off_map y (y.valid.d a) s d).2
  have on (a) : On Oᶜ (X.null R E a) := Class.HasMap.preimage
    ((y.q a).off s (far <| y.valid.line · |>.2) (far <| y.valid.line' · |>.2) fun i j => by sites [(y.valid.diag a i j).2]).2 (Class.bot _)
  have os : On Oᶜ (R.space (X.line · * E)) := Class.inter _ fun i => Class.comap _ <| by
    obtain ⟨C, -, o, -, g⟩ := Real.exists_coeff (y.mem i); change On _ (R.Γ _); rw [g]; sites [Real.off (y.mem i), (R.M (X.line i * E)).on_space]
  have i {n} [Finite n] {Z : Ω.Sub n} (o : On Oᶜ Z) := (On.indep_compl q o).symm
  have k : Acts (X.diff R E) (R.space (X.line · * E) ⊓ Q.pow α) (X.null R E) :=
    ⟨fun m => ⟨y.acts.top m.1, apply_mem_pow (i (od _)) m.2⟩, y.acts.rel, fun m => y.acts.square m.1⟩
  have e {Z} (z : On Oᶜ Z) (a) : exc (Z ⊓ Q.pow α) (X.null R E a) = exc Z (X.null R E a) * rk Q := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, rk_inf_pow (i z), rk_inf_pow (i (Class.inf _ z (on a))), sub_mul]
  trans hom (X.diff R E) (R.space (X.line · * E) ⊓ Q.pow α) (X.null R E) a
  · refine le_trans ?_ (excess_mono₃ (le_inf (c := Z) (fun x m => (z x m).1) fun x m => mem_preimage.2 (z x m).2.1) le_rfl)
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; refine sub_le_sub_left (rk_mono fun x m => ⟨m.1, ?_⟩) _
    obtain ⟨u, p, b⟩ := mem_sup_image.1 m.2; obtain ⟨w, p, c⟩ := mem_sup_iff.1 (t p)
    have c : X.diff R E (a + 1) (u - w) ∈ X.null R E a := k.rel (a := a + 1) c
    have := add_mem b c; rw [map_sub, sub_add_sub_cancel] at this; exact (z x m.1).2.2 w p this
  rw [mul_assoc, ← y.hom_eq, k.hom_eq, y.acts.hom_eq, e os]; simp only [image_inf_pow (i (od _)) (i os), e (Class.HasMap.image (od _) os)]; exact le_of_eq (by ring)

end Pre.Within

def direct (Z : ℕ → α → Term Ω G P ι Unit) (T : Stop Ω G P ι) (d : Ω.Map α α) : Complex Ω G P ι α :=
  ⟨T, fun a => directSumSub₄ (Z a · |>.top), fun a => directSumSub₄ (Z a · |>.null T.toTuple id 1), fun _ => d⟩

theorem direct_along {Z : ℕ → α → Term Ω G P ι Unit} {d} : ((direct Z T d).along l).top a = directSumSub₄ (Z a · |>.along (T :: l) |>.top) ∧
    ((direct Z T d).along l).rel a = directSumSub₄ (Z a · |>.along (T :: l) |>.rel) := by
  have top (Z : ℕ → α → Term Ω G P ι Unit) (T a) : (direct Z T d).top a = directSumSub₄ (Z a · |>.hang T |>.top) := by
    simp only [Complex.top, direct, pow_eq_piSubspace_const (a := α), piSubspace_inf, Term.hang_top, pow_unit]
  induction l generalizing Z T with
  | nil => exact ⟨top .., rfl⟩
  | cons T' l i =>
    rw [show (direct Z T d).along (T' :: l) = (direct (Z · · |>.hang T) T' d).along l from congrArg (Complex.along · l) (Complex.ext rfl rfl (funext (top Z T)) (funext fun a => ?_) rfl)]
    exact i
    change directSumSub₄ _ ⊓ _ ⊔ (direct Z T d).top a ⊓ _ = directSumSub₄ _
    simp only [top, pow_eq_piSubspace_const (a := α), piSubspace_inf, piSubspace_sup]; simp only [Term.null, Term.hang_rel, pow_unit]; rfl

theorem valid_direct {Z : ℕ → α → Term Ω G P ι Unit} {d u} (h : ∀ i, (Z a i).Valid F (U \ T.sites)) (z : ∀ i, (Z a i).rel = ⊥) (s : ∀ i, (Z a i).IsSlim F u) (t : T.IsSlim F v)
    (l : T.sites ⊆ U) : ((direct Z T d).term a).Valid F U ∧ ((direct Z T d).term a).IsSumOfHangingFrames F U := by
  have y (i) := ((h i).hang' t.mem (t.fits t) ((s i).fits t) Set.disjoint_sdiff_left).mono (Set.union_subset Set.sdiff_subset l)
  have k {P : Class Ω} {Z : α → _} (h : ∀ i, P (Z i)) : P (directSumSub₄ Z) := P.inter fun i => P.comap (h i)
  refine ⟨⟨t.mem, t.fits t, ⟨k (y · |>.const.1), k (y · |>.const.2)⟩, l, k (y · |>.on_source), k (y · |>.on_rel), (piSubspace_mono (y · |>.rel_le)).trans (direct_along (l := []) (d := d)).1.ge⟩,
    (Z a · |>.toStop), (Z a · |>.source), u, fun i => ⟨s i, (h i).sites, On.mono (h i).on_source fun _ m => ⟨m.1.1, not_or.2 ⟨m.2, m.1.2⟩⟩⟩,
    congrArg directSumSub₄ (funext fun i => by simp [Term.top]), congrArg directSumSub₄ (funext fun i => ?_)⟩
  simp only [Term.null, Term.top, z, pow_unit, bot_inf_eq, bot_sup_eq]; rw [inf_assoc, inf_eq_right.2 (((Z a i).diagonalSum_le_inf ..).trans inf_le_left)]; rfl

theorem along_top' {Y : Complex Ω G P ι α} : (Y.along l).top a = Y.top a ⊓ (spaces l).pow α := (congrArg Term.top Complex.along_term).trans Term.along_top
theorem along_d' {Y : Complex Ω G P ι α} : (Y.along l).d = Y.d := by induction l generalizing Y with | nil => rfl | cons T l i => exact i (Y := Y.hang T)

variable {Y : Complex Ω G P ι Unit} {X : Pre 𝒜 Unit} {C : Round.Cx 𝒜.bundles} {f : ℕ → Matrix Unit C.ι (Op K)} {e : ℕ → Ω.Map Unit Unit} {c : 𝒜.Line → Ω.Sub Unit}

variable (R Y X C f e c E M U O Q k) in
structure Setting : Prop where
  valid : Y.Valid F U
  proj : ∀ a, Projects (e a) (Y.top a) F U
  map : X.IsMap (view C) f U
  target : X.Within R U E
  source : (view C).Within R U E
  bound : ∀ i, -k ≤ C.deg i
  wide : ∀ i, 1 ≤ 𝒜.width ((view C).line i * E)
  sub : O ⊆ R.U
  off : Disjoint O (U ∪ 𝒜.sites E)
  on : On O Q
  root : R.M (X.line () * E) = M.toTuple
  coeff : ∀ L ∈ R.lines, F.const (c L) ∧ c L ⊓ (R.M L).space = R.Γ L ⊓ Q ∧ ∀ V, On V Q → On ((R.U ∪ (R.M L).sites)ᶜ ∪ V) (c L)
  diff : ∀ a ≤ k, ∀ x ∈ R.Γ (X.line () * E), X.diff R E (a + 2) x = Y.d a (e (a + 1) x)

variable (R C c E M) in
def cell (a : ℕ) (i : C.ι) : Term Ω G P ι Unit := ⟨⟨R.M ((view C).line i * E), M.cell⟩, if C.deg i = -(a + 1 : ℕ) then c ((view C).line i * E) else ⊥, ⊥⟩

variable (R C c E M T) in
def free : Complex Ω G P ι C.ι := direct (cell E R M C c) T ((view C).diff R E 0)

variable (R Y X C e E M T U O Q k l r E') in
structure Tests : Prop where
  within : ∃ V W, Disjoint W (V ∪ 𝒜.sites E) ∧ W ⊆ R.U ∧ On W Q ∧ (X.mul r E').Within R V E ∧ ((view C).mul r E').Within R V E ∧ ∀ f, X.IsMap (view C) f U →
    ((X.cone (view C) f).mul r E').Valid V
  target : ∀ a ≤ k, Reads (R.Γ (X.line () * E) ⊓ Q) ((X.mul r E').null R E (a + 1)) (R.Γ (X.line () * E) ⊓ Q ⊓ Y.top a ⊓ spaces (T :: l)) ((Y.along (M :: T :: l)).rel a) ∧
    ∀ x ∈ R.Γ (X.line () * E) ⊓ Q, x - e a x ∈ (X.mul r E').null R E (a + 1)
  source : ∀ i, Reads (R.Γ ((view C).line i * E) ⊓ Q) (R.op ((view C).line i * E) ((view C).line i * E' * E) r).ker (R.Γ ((view C).line i * E) ⊓ Q ⊓ spaces (T :: l))
    ((reverse M.cell T l).null (R.M ((view C).line i * E)) id 1)
  path : ∃ v, IsPath F v ∅ (T :: l)
  turns : Turns S (T :: l)
  sub : sitesOf (T :: l) ⊆ O
  off : On (sitesOf (T :: l))ᶜ Q

namespace Setting
variable [Fact 𝒜.Tied] (s : Setting U E R O Q k M Y X C f e c)
include s

theorem mem_source {x} : x ∈ (free E R M T C c).source a ↔ x ∈ R.space ((view C).line · * E) ⊓ Q.pow _ ∧ ∀ i, C.deg i ≠ -(a + 1 : ℕ) → x i = 0 := by
  simp only [free, direct, Real.space, pow_eq_piSubspace_const (a := C.ι), piSubspace_inf, mem_piSubspace, ← forall_and, cell, Term.top, pow_unit]
  refine forall_congr' fun i => ?_
  split; exact (SetLike.ext_iff.1 (s.coeff _ (s.source.mem i)).2.1 _).trans (and_iff_left (absurd ‹_›)).symm
  rw [bot_inf_eq, Lin.Sub.mem_bot]; exact ⟨fun h => ⟨h ▸ zero_mem _, fun _ => congrFun h ()⟩, fun h => funext fun _ => h.2 ‹_›⟩

theorem on_cell (l : A ⊆ O) (q : On Aᶜ Q) (a i) : (cell E R M C c a i).sites ⊆ Aᶜ ∧ On (Aᶜ \ (cell E R M C c a i).sites) (cell E R M C c a i).source := by
  have d := Set.disjoint_left.1 (Real.off (s.source.mem i))
  refine ⟨fun _ m k => d (s.sub (l k)) m, ?_⟩
  dsimp only [cell]; split; swap; exact Class.bot _
  exact On.mono ((s.coeff _ (s.source.mem i)).2.2 _ (On.inter s.on q))
    (Set.union_subset (fun _ m => ⟨fun k => m (.inl (s.sub (l k))), fun k => m (.inr k)⟩) fun _ m => ⟨m.2, d (s.sub m.1)⟩)

theorem keeps (o : On O B) {x} (m : x ∈ B.pow _) : (view C).diff R E 0 x ∈ B.pow _ ∧ ∀ a b, e b (R.map ((view C).line · * E) (X.line · * E) (f a) x) ∈ B ∧
    R.map ((view C).line · * E) (X.line · * E) (f a) x ∈ B :=
  ⟨apply_mem_pow (On.indep_compl o (s.source.off_map s.source (s.map.source.d 0) s.sub s.off).2).symm m, fun a b =>
    have h := mem_pow.1 (apply_mem_pow (On.indep_compl o (s.target.off_map s.source (s.map.maps a) s.sub s.off).2).symm m) (); ⟨(s.proj b).keeps (by sites [s.off]) h, h⟩⟩

theorem d_mem {x} (m : x ∈ (free E R M T C c).source (a + 1)) : (view C).diff R E 0 x ∈ (free E R M T C c).source a := by
  rw [s.mem_source] at m ⊢
  refine ⟨⟨(s.source.d 0).mem x, (s.keeps s.on m.1.2).1⟩, fun i n => Finset.sum_eq_zero fun j _ => ?_⟩
  by_cases z : (view C).d 0 i j = 0; simp only [Matrix.of_apply, z, Real.op_zero', Op.zero_apply]
  rw [m.2 j (by have := (C.d_mem i j).2 z; omega), map_zero]

theorem on_Γ {L} (h : L ∈ R.lines) : On Uᶜ (R.Γ L ⊓ Q) := by
  obtain ⟨C, -, o, -, g⟩ := Real.exists_coeff h; rw [g]; sites [s.on, s.off, Real.off h, s.target.sub, (R.M L).on_space]

theorem f_mem {x} (m : x ∈ (free E R M T C c).source a) : letI y := R.map ((view C).line · * E) (X.line · * E) (f (a + 1)) x
    y ∈ R.Γ (X.line () * E) ⊓ Q ∧ e a y ∈ R.Γ (X.line () * E) ⊓ Q ⊓ Y.top a :=
  have h : _ ∈ R.Γ (X.line () * E) ⊓ Q := ⟨Real.space_unit.le ((s.target.mat s.source (s.map.maps (a + 1))).mem x), ((s.keeps s.on (s.mem_source.1 m).1.2).2 _ 0).2⟩
  ⟨h, (s.proj a).keeps (s.on_Γ (s.target.mem _)) h, (s.proj a).mem _⟩

variable (t : Tests U E E' R O Q k M T l r Y X C e)
include t

theorem reads : Reads (R.space ((view C).line · * E) ⊓ Q.pow _) (((view C).mul r E').null R E (a + 1)) (((free E R M T C c).along l).top a) (((free E R M T C c).along l).rel a) := by
  rw [free, direct_along.1, direct_along.2, Real.space, pow_eq_piSubspace_const, piSubspace_inf, Pre.null_eq]
  refine .represents_pi fun i => ?_
  rw [Pre.mul_q, Pre.mul_line, Pre.mul_line', ← Real.Γ]
  obtain ⟨v, p⟩ := t.path; have g := (s.coeff _ (s.source.mem i)).2.1; have o := s.on_cell t.sub t.off a i
  rw [along_rel (Y := cell E R M C c a i) t.turns ⟨o.2, Class.bot _⟩ o.1 (p.off disjoint_compl_left), Term.along_top]
  simp only [cell, Term.top, pow_unit, view_q, bot_inf_eq, bot_sup_eq]; split
  · rw [g, one_mul]; exact ⟨(t.source i).le, (t.source i).onto, fun x m => ((t.source i).iff x m).trans (by rw [Lin.Sub.mem_inf, and_iff_right (Lin.Sub.mem_inf.1 m).1])⟩
  · exact ⟨by simp, fun _ _ => by simp, by simp⟩

theorem diff_mem_top_along {x} (m : x ∈ ((free E R M T C c).along l).top a) : (∀ b, a = b + 1 → (view C).diff R E 0 x ∈ ((free E R M T C c).along l).top b) ∧
    letI y := R.map ((view C).line · * E) (X.line · * E) (f (a + 1)) x
    e a y ∈ R.Γ (X.line () * E) ⊓ Q ⊓ Y.top a ⊓ spaces (T :: l) ∧ (a ≤ k → y - e a y ∈ (X.mul r E').null R E (a + 1)) := by
  have top (a) : ((free E R M T C c).along l).top a = (free E R M T C c).source a ⊓ (spaces (T :: l)).pow _ := by rw [along_top', spaces_cons, pow_inf', ← inf_assoc]; rfl
  simp only [top] at m ⊢; have h := s.keeps (On.mono (on_spaces _) t.sub) m.2
  exact ⟨fun b e => ⟨s.d_mem (e ▸ m.1), h.1⟩, ⟨(s.f_mem m.1).2, (h.2 ..).1⟩, fun l => (t.target a l).2 _ (s.f_mem m.1).1⟩

theorem lowers (i : a ≤ k) {y} (m : y ∈ R.Γ (X.line () * E) ⊓ Q ⊓ Y.top (a + 1) ⊓ spaces (T :: l)) :
    X.diff R E (a + 2) y = Y.d a y ∧ Y.d a y ∈ R.Γ (X.line () * E) ⊓ Q ⊓ Y.top a ⊓ spaces (T :: l) :=
  have o := On.mono (s.valid.on_d a) Set.sdiff_subset
  ⟨by rw [s.diff a i y m.1.1.1, (s.proj _).fix y m.1.2], ⟨Split.apply_mem (On.indep_compl o (s.on_Γ (s.target.mem _))) m.1.1, apply_mem (s.valid.top a) m.1.2⟩,
    Split.apply_mem (On.indep_compl o (by sites [on_spaces (T :: l), t.sub, s.off])) m.2⟩

theorem first (i : a ≤ k) {y z x} (m : y ∈ R.Γ (X.line () * E) ⊓ Q ⊓ Y.top (a + 1) ⊓ spaces (T :: l)) (n : z ∈ ((free E R M T C c).along l).top a)
    (p : x ∈ R.Γ (X.line () * E) ⊓ Q ⊓ Y.top a ⊓ spaces (T :: l)) : letI z := R.map ((view C).line · * E) (X.line · * E) (f (a + 1)) z
    x - (X.diff R E (a + 2) y + z) ∈ (X.mul r E').null R E (a + 1) ↔ x - (Y.d a y + e a z) ∈ (Y.along (M :: T :: l)).rel a := by
  rw [← (t.target a i).1.iff _ (sub_mem p (add_mem (s.lowers t i m).2 (s.diff_mem_top_along t n).2.1)), (s.lowers t i m).1, ← add_mem_cancel_right ((s.diff_mem_top_along t n).2.2 i)]
  exact iff_of_eq (congrArg _ (by abel))

theorem homology_le : ((free E R M T C c).along l).homology (a + 1) ≤ rk Q * R.sec.scale * ((view C).mul r E').h E (a + 2) := by
  obtain ⟨V, W, d, u, q, -, z, -⟩ := t.within
  refine z.excess_le_rank_mul_scale_mul q u d (s.reads t (a := a + 2)).onto fun x m => ⟨(s.reads t).le m.1, ((s.reads t).iff _ ((s.diff_mem_top_along t m.1).1 a rfl)).2 ?_, fun y p h =>
    mem_sup_image.2 ⟨y, p, by rw [along_d']; exact ((s.reads t).iff _ (sub_mem (Lin.Sub.mem_inf.1 m).1 ((s.diff_mem_top_along t p).1 _ rfl))).1 h⟩⟩
  have := mem_preimage.1 m.2; rwa [along_d'] at this

omit s t in
theorem mul_cone : (X.cone (view C) f).mul r E' = (X.mul r E').cone ((view C).mul r E') f := by unfold Pre.mul Pre.cone; congr 1; ext1 (_ | _) <;> rfl; ext1 _; ext1 (_ | _) <;> rfl

omit t in
theorem neg_diff (x) : R.map (((view C).mul r E').line · * E) (((view C).mul r E').line · * E) (-((view C).mul r E').d a) x = -(view C).diff R E 0 x := by
  have := (s.source.mat s.source .zero).map_sub (s.source.d 0) x; rwa [zero_sub, Real.map_zero, Lin.Map.zero_apply, zero_sub] at this

theorem cone_le (i : a + 3 ≤ k) : letI Z := (Y.along (M :: T :: l)).cone ((free E R M T C c).along l) fun a => (e a).comp (R.map ((view C).line · * E) (X.line · * E) (f (a + 1)))
    exc (Z.cycles (a + 2) ⊓ (c (X.line () * E)).prod ⊤) (Z.bounds (a + 2)) ≤ rk Q * R.sec.scale * ((X.cone (view C) f).mul r E').h E (a + 3) := by
  obtain ⟨V, W, d, u, q, y, z, valid⟩ := t.within
  have stop : ((free E R M T C c).along l).toStop = (Y.along (M :: T :: l)).toStop := by
    change (Complex.term _ 0).toStop = (Complex.term _ 0).toStop; simp only [Complex.along_term, Term.along_toStop, List.getLastD_cons]; rfl
  have top (a) : R.Γ (X.line () * E) ⊓ Q ⊓ Y.top a ⊓ spaces (T :: l) = (Y.along (M :: T :: l)).top a ⊓ c (X.line () * E) := by
    rw [← (s.coeff _ (s.target.mem ())).2.1, s.root, along_top', pow_unit, spaces_cons (T := M)]; ac_rfl
  replace valid := valid f s.map; rw [mul_cone] at valid ⊢
  have space (u v) : Sum.elim u v ∈ R.space (((X.mul r E').cone ((view C).mul r E') f).line · * E) ⊓ Q.pow _ ↔
      u ∈ R.Γ (X.line () * E) ⊓ Q ∧ v ∈ R.space ((view C).line · * E) ⊓ Q.pow _ := by
    simp only [Real.space, pow_eq_piSubspace_const, piSubspace_inf, mem_piSubspace, Sum.forall, Unique.forall_iff]; rfl
  refine Pre.Within.excess_le_rank_mul_scale_mul { y with valid, mem := Sum.forall.2 ⟨y.mem, z.mem⟩, mem' := Sum.forall.2 ⟨y.mem', z.mem'⟩ } q u d
    (T := (R.Γ (X.line () * E) ⊓ Q ⊓ Y.top (a + 3) ⊓ spaces (T :: l)).prod (((free E R M T C c).along l).top (a + 2))) (fun x m => ?_) fun x m => ?_ <;>
    obtain ⟨u, v, rfl⟩ := exists_elim x
  · rw [space] at m; obtain ⟨u', p, b⟩ := mem_sup_iff.1 ((t.target _ i).1.onto m.1); obtain ⟨v', p', b'⟩ := mem_sup_iff.1 ((s.reads t (a := a + 2)).onto m.2)
    exact mem_sup_iff.2 ⟨Sum.elim u' v', mem_prod.2 ⟨p, p'⟩, by rw [← Sum.elim_sub_sub, Pre.cone_null]; exact ⟨b, b'⟩⟩
  obtain ⟨⟨p, p'⟩, b, b'⟩ := (mem_cycles stop).1 m.1; rw [along_d'] at b b'
  replace p := (top _).ge ⟨p, (mem_prod.1 m.2).1⟩
  refine ⟨(space ..).2 ⟨p.1.1, (s.reads t).le p'⟩, ?_, fun x m h => ?_⟩
  · rw [Pre.cone_diff]; refine (Pre.cone_null (a := a + 1) ..).2 ⟨?_, ?_⟩
    · have := s.first t (by omega) p p' (zero_mem _); simp only [zero_sub, neg_mem_iff] at this; exact this.2 b
    · rw [s.neg_diff]; exact neg_mem (((s.reads t).iff _ ((s.diff_mem_top_along t p').1 a rfl)).2 b')
  obtain ⟨u', v', rfl⟩ := exists_elim x; replace m := mem_prod.1 m
  rw [Pre.cone_diff, ← Sum.elim_sub_sub, Pre.cone_null] at h; rw [s.neg_diff, sub_neg_eq_add] at h
  refine (mem_bounds stop).2 ⟨u', ((top _).le m.1).1, v', m.2, ?_⟩; rw [along_d', along_d']
  exact ⟨(s.first t (by omega) m.1 m.2 p).1 h.1, ((s.reads t).iff _ (add_mem p' ((s.diff_mem_top_along t m.2).1 _ rfl))).1 h.2⟩

theorem within : ∃ V, ((X.mul r E').cone ((view C).mul r E') f).Within R V E :=
  have ⟨V, _, _, _, _, y, z, valid⟩ := t.within
  ⟨V, { y with valid := mul_cone (f := f) ▸ valid f s.map, mem := Sum.forall.2 ⟨y.mem, z.mem⟩, mem' := Sum.forall.2 ⟨y.mem', z.mem'⟩ }⟩

omit t in
theorem cone_diff (y z) : ((X.mul r E').cone ((view C).mul r E') f).diff R E (a + 1) (Sum.elim y z) =
    Sum.elim (X.diff R E (a + 1) y + R.map ((view C).line · * E) (X.line · * E) (f a) z) (-(view C).diff R E 0 z) :=
  (Pre.cone_diff ..).trans (congrArg _ (s.neg_diff z))

theorem eq_zero {x} (m : x ∈ ((free E R M T C c).along l).top a) : x = 0 ∨ a < k :=
  or_iff_not_imp_right.2 fun n => funext fun i => (s.mem_source.1 (along_top'.le m).1.1).2 i (by have := s.bound i; omega)

theorem d_rel {x} (m : x ∈ ((free E R M T C c).along l).top (a + 1)) (n : x ∈ ((free E R M T C c).along l).rel (a + 1)) :
    (view C).diff R E 0 x ∈ ((free E R M T C c).along l).rel a := by
  obtain ⟨V, -, -, -, -, -, z, -⟩ := t.within
  exact ((s.reads t).iff _ ((s.diff_mem_top_along t m).1 a rfl)).1 (z.acts.rel (a := a + 2) (((s.reads t).iff x m).2 n))

theorem d_d {x} (m : x ∈ ((free E R M T C c).along l).top (a + 2)) : (view C).diff R E 0 ((view C).diff R E 0 x) ∈ ((free E R M T C c).along l).rel a := by
  rw [(s.source.d 0).map_mul (s.source.d 0), show (view C).d 0 * (view C).d 0 = 0 from C.square, Real.map_zero]; exact zero_mem _

theorem f_rel {x} (m : x ∈ ((free E R M T C c).along l).top a) (n : x ∈ ((free E R M T C c).along l).rel a) :
    e a (R.map ((view C).line · * E) (X.line · * E) (f (a + 1)) x) ∈ (Y.along (M :: T :: l)).rel a := by
  obtain rfl | i := s.eq_zero t m; simp only [map_zero, zero_mem]
  obtain ⟨V, w⟩ := s.within t
  have h := w.acts.rel (a := a + 1 + 1) ((Pre.cone_null 0 x).2 ⟨zero_mem _, ((s.reads t).iff x m).2 n⟩); rw [s.cone_diff, Nat.add_sub_cancel, Pre.cone_null] at h
  have k := s.first t i.le (zero_mem _) m (zero_mem _); simp only [zero_sub, neg_mem_iff] at k
  simpa only [map_zero, zero_add] using k.1 h.1

theorem f_d {x} (m : x ∈ ((free E R M T C c).along l).top (a + 1)) : Y.d a (e (a + 1) (R.map ((view C).line · * E) (X.line · * E) (f (a + 1 + 1)) x)) -
    e a (R.map ((view C).line · * E) (X.line · * E) (f (a + 1)) ((view C).diff R E 0 x)) ∈ (Y.along (M :: T :: l)).rel a := by
  obtain rfl | i := s.eq_zero t m; simp only [map_zero, sub_zero, zero_mem]
  obtain ⟨V, w⟩ := s.within t; obtain ⟨W, -, -, -, -, y, -⟩ := t.within
  have n := s.diff_mem_top_along t m; have h := w.acts.square (a := a + 1 + 1 + 1) ((Pre.cone_space 0 x).2 ⟨zero_mem _, ((s.reads t).le m).1⟩)
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, s.cone_diff, s.cone_diff, Pre.cone_null] at h
  have k := s.first t (by omega) n.2.1 (neg_mem (n.1 a rfl)) (zero_mem _); simp only [zero_sub, neg_mem_iff, map_neg, ← sub_eq_add_neg] at k
  have j : X.diff R E (a + 2) _ ∈ (X.mul r E').null R E (a + 1) := y.acts.rel (a := a + 2) (n.2.2 i.le)
  replace j := sub_mem h.1 j; simp only [map_zero, zero_add, map_neg, map_sub, ← sub_eq_add_neg, sub_sub_sub_cancel_left] at j
  exact k.1 j

omit t in
theorem isMap (t : Tests U E E' R O Q k M T [] r Y X C e) (slim : M.IsSlim F v) (a : A ⊆ O) (d : Disjoint A T.sites) (q : On Aᶜ Q) : (free E R M T C c).Valid F Aᶜ ∧
    (∀ a, ((free E R M T C c).term a).IsSumOfHangingFrames F Aᶜ) ∧
      (Y.along [M, T]).IsMap (free E R M T C c) (fun a => (e a).comp (R.map ((view C).line · * E) (X.line · * E) (f (a + 1)))) F Aᶜ := by
  obtain ⟨w, wT, -⟩ := t.path
  have sub : T.sites ⊆ O := Set.subset_union_left.trans t.sub
  have oQ : On T.sitesᶜ Q := On.mono t.off (Set.compl_subset_compl.2 Set.subset_union_left)
  have far : Oᶜ ⊆ Aᶜ \ T.sites := fun _ m => ⟨(m <| a ·), (m <| sub ·)⟩
  have m := s.source.mem
  obtain ⟨u, le⟩ := Finite.exists_le fun p : C.ι × _ => 𝒜.width ((view C).line p.1 * E) p.2
  have thin (i) : Stop.IsSlim ⟨R.M ((view C).line i * E), M.cell⟩ F u :=
    ⟨(R.frame _ (m i) · |>.1), fun j b => (R.frame _ (m i) j).2.2 b ▸ ⟨s.wide i _, le (i, j, b)⟩, slim.small, slim.peak⟩
  have terms (b) := valid_direct (Z := cell E R M C c) (a := b) (d := (view C).diff R E 0) (U := Aᶜ) (fun i => by
    have o := s.on_cell (Set.union_subset a sub) (Set.compl_union .. ▸ On.inter q oQ) b i; rw [Set.compl_union] at o
    exact ⟨(thin i).mem, (thin i).fits (thin i), ⟨by dsimp only [cell]; split; exacts [(s.coeff _ (m i)).1, Class.bot _], Class.bot _⟩, o.1, o.2, Class.bot _, bot_le⟩)
    (fun _ => rfl) thin wT d.subset_compl_left
  have od := s.source.off_map s.source (s.map.source.d 0) s.sub s.off; have of (a) := s.target.off_map s.source (s.map.maps a) s.sub s.off
  refine ⟨⟨(terms · |>.1), fun _ => od.1, fun _ => On.mono od.2 far, ?_, ?_, fun a => ?_⟩, (terms · |>.2), rfl, fun a => Class.HasMap.comp (s.proj a).const (of _).1,
    fun a => Class.HasMap.comp (On.mono (s.proj a).on ((s.off.mono_right Set.subset_union_left).subset_compl_left.trans far)) (On.mono (of _).2 far), ?_, ?_, fun a x m => ?_⟩
  · exact fun a => image_le_iff.2 fun x m => mem_preimage.2 (s.d_mem m)
  · exact fun a => image_le_iff.2 fun x m => mem_preimage.2 (s.d_rel t ((terms (a + 1)).1.rel_le m) m)
  · exact image_le_iff.2 (image_le_iff.2 fun x m => mem_preimage.2 (mem_preimage.2 (s.d_d t m)))
  · refine fun a => image_le_iff.2 fun x m => ?_; rw [mem_preimage, Lin.Map.comp_apply]
    have h := (s.f_mem m).2; rw [← (s.coeff _ (s.target.mem ())).2.1, s.root] at h; exact Lin.Sub.mem_inf.2 ⟨h.2, (pow_unit _).ge h.1.2⟩
  · refine fun a => image_le_iff.2 fun x m => ?_; rw [mem_preimage, Lin.Map.comp_apply]; exact s.f_rel t ((terms a).1.rel_le m) m
  · rw [Lin.Map.comp_apply, Lin.Map.comp_apply, along_d']; exact s.f_d t m

end Setting
end SteinbergForms.Cycle.Small
