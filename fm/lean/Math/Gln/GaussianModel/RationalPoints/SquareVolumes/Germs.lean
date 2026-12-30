import Gln.GaussianModel.RationalPoints.Scalars.Defs

noncomputable section
namespace GaussianFoundations.Points.Square
open Lin.Sub Filter
variable {I ι κ α : Type} (l : Filter I) {L : Lin}

def column {V : Type} [AddCommGroup V] : (I → ι → V) →+ (ι → Germ l V) := .mk' (fun x i => ((x · i) : I → V)) fun _ _ => rfl

section
variable {V : Type} [AddCommGroup V]

theorem column_surjective : Function.Surjective (column l (ι := ι) (V := V)) :=
  fun x => ⟨fun n i => (x i).out n, funext fun i => Quotient.out_eq (x i)⟩

theorem column_eq [Finite ι] {x y : I → ι → V} : column l x = column l y ↔ ∀ᶠ n in l, x n = y n := by
  simp only [funext_iff, eventually_all]; exact forall_congr' fun _ => Germ.coe_eq

theorem app_column (f : Mat ι κ) (x : I → ι → V) : f.app (column l x) = column l fun n => f.app (x n) := by
  ext a
  refine (f.app_natural (Germ.coeAddHom l) (fun i n => x n i) a).trans (congrArg (Germ.coeAddHom l) (funext fun n => ?_))
  exact (f.app_natural (Pi.evalAddMonoidHom (fun _ => V) n) (fun i n => x n i) a).symm

end

def germGroup (X : I → L.Sub ι) : AddSubgroup (ι → Germ l L.M) := (AddSubgroup.pi .univ fun n => (X n).group).map (column l)

theorem mem_germGroup [Finite ι] {X : I → L.Sub ι} {x} : column l x ∈ germGroup l X ↔ ∀ᶠ n in l, x n ∈ X n := by
  classical
  refine ⟨fun ⟨y, h, e⟩ => ((column_eq l).1 e).mono fun n e => e ▸ h n trivial, fun h => ?_⟩
  exact ⟨fun n => if x n ∈ X n then x n else 0, fun n _ => by dsimp; split <;> simp [*], (column_eq l).2 (h.mono fun n h => by simp [h])⟩

theorem image_germGroup [Finite ι] [Finite κ] {X : I → L.Sub ι} {Y : I → L.Sub κ} {f : (ι → L.M) → κ → L.M} {F : (ι → Germ l L.M) → κ → Germ l L.M}
    (e : ∀ x, F (column l x) = column l fun n => f (x n)) (h : ∀ n y, y ∈ Y n ↔ ∃ x ∈ X n, f x = y) (y) :
    y ∈ germGroup l Y ↔ ∃ x ∈ germGroup l X, F x = y := by
  constructor
  · rintro ⟨y, m, rfl⟩
    choose x a b using fun n => (h n _).1 (m n trivial)
    exact ⟨column l x, ⟨x, fun n _ => a n, rfl⟩, by simp [e, b]⟩
  · rintro ⟨_, ⟨x, m, rfl⟩, rfl⟩
    exact ⟨_, fun n _ => (h n _).2 ⟨_, m n trivial, rfl⟩, (e x).symm⟩

variable [Finite ι] [Finite κ] [Finite α]

theorem germGroup_top : germGroup l (fun _ => (⊤ : L.Sub ι)) = ⊤ :=
  AddSubgroup.ext <| (column_surjective l).forall.2 fun x => by simp [mem_germGroup]

theorem germGroup_inf (X Y : I → L.Sub ι) : germGroup l (fun n => X n ⊓ Y n) = germGroup l X ⊓ germGroup l Y :=
  AddSubgroup.ext <| (column_surjective l).forall.2 fun x => by simp [mem_germGroup]

theorem germGroup_map (f : Mat ι κ) (X : I → L.Sub ι) : germGroup l (fun n => (X n).map f) = (germGroup l X).map f.app :=
  AddSubgroup.ext (image_germGroup l (app_column l f) fun _ _ => .rfl)

theorem germGroup_comap (f : Mat κ ι) (X : I → L.Sub ι) : germGroup l (fun n => (X n).comap f) = (germGroup l X).comap f.app :=
  AddSubgroup.ext <| (column_surjective l).forall.2 fun x => by simp [app_column, mem_germGroup]

variable (L) in
def Germs : Lin where
  M := Germ l L.M
  IsSub X := ∃ Y, germGroup l Y = X
  top := ⟨_, germGroup_top l⟩
  inf := by rintro _ _ _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩; exact ⟨_, germGroup_inf l X Y⟩
  map := by rintro _ _ _ _ f _ ⟨X, rfl⟩; exact ⟨_, germGroup_map l f X⟩
  comap := by rintro _ _ _ _ f _ ⟨X, rfl⟩; exact ⟨_, germGroup_comap l f X⟩

def germ (X : I → L.Sub ι) : (Germs l L).Sub ι := ⟨germGroup l X, X, rfl⟩

def element (x : I → ι → L.M) : ι → (Germs l L).M := column l x

variable {l} {X Y : I → L.Sub ι}

omit [Finite ι] in
theorem germ_surjective (X : (Germs l L).Sub ι) : ∃ Y, germ l Y = X :=
  let ⟨Y, h⟩ := X.isSub; ⟨Y, Lin.Sub.ext fun x => SetLike.ext_iff.1 h x⟩

@[simp] theorem mem_germ {x} : element l x ∈ germ l X ↔ ∀ᶠ n in l, x n ∈ X n := mem_germGroup l

omit [Finite ι] in
theorem germ_ext {X Y : (Germs l L).Sub ι} (h : ∀ x, element l x ∈ X ↔ element l x ∈ Y) : X = Y :=
  Lin.Sub.ext ((column_surjective l).forall.2 h)

theorem germ_le : germ l X ≤ germ l Y ↔ ∀ᶠ n in l, X n ≤ Y n := by
  constructor
  · intro h
    have (n : I) : ∃ x ∈ X n, x ∈ Y n → X n ≤ Y n := by
      by_cases c : X n ≤ Y n
      exacts [⟨0, zero_mem _, fun _ => c⟩, let ⟨x, a, b⟩ := SetLike.not_le_iff_exists.1 c; ⟨x, a, (absurd · b)⟩]
    choose x a b using this
    exact (mem_germ.1 (h (mem_germ.2 (.of_forall a)))).mono b
  · exact fun h => (column_surjective l).forall.2 fun x m => mem_germ.2 (h.mp ((mem_germ.1 m).mono fun _ m h => h m))

theorem germ_eq : germ l X = germ l Y ↔ ∀ᶠ n in l, X n = Y n := by simp [le_antisymm_iff, germ_le]

variable (X Y)

@[simp] theorem germ_top : germ l (fun _ => (⊤ : L.Sub ι)) = ⊤ := germ_ext (by simp)
theorem germ_inf : germ l (fun n => X n ⊓ Y n) = germ l X ⊓ germ l Y := germ_ext (by simp)

theorem germ_map (f : Mat ι κ) : germ l (fun n => (X n).map f) = (germ l X).map f :=
  Lin.Sub.ext fun x => SetLike.ext_iff.1 (germGroup_map l f X) x

theorem germ_comap (f : Mat κ ι) : germ l (fun n => (X n).comap f) = (germ l X).comap f :=
  Lin.Sub.ext fun x => SetLike.ext_iff.1 (germGroup_comap l f X) x

@[simp] theorem germ_bot : germ l (fun _ => (⊥ : L.Sub ι)) = ⊥ :=
  let ⟨_, e⟩ := germ_surjective (⊥ : (Germs l L).Sub ι)
  le_bot_iff.1 (e ▸ germ_le.2 (by simp))

theorem germ_prod (Y : I → L.Sub κ) : germ l (fun n => (X n).prod (Y n)) = (germ l X).prod (germ l Y) := by
  simp only [Lin.Sub.prod, germ_inf, germ_comap]

theorem germ_sup : germ l (fun n => X n ⊔ Y n) = germ l X ⊔ germ l Y := by simp only [Lin.Sub.sup_eq_map, germ_map, germ_prod]

theorem germ_inter (X : α → I → L.Sub ι) : germ l (fun n => inter fun a => X a n) = inter fun a => germ l (X a) := germ_ext (by simp)
theorem germ_pi (X : α → I → L.Sub ι) : germ l (fun n => Lin.Sub.pi fun a => X a n) = Lin.Sub.pi fun a => germ l (X a) := by
  simp only [Lin.Sub.pi, germ_inter, germ_comap]

theorem germ_left : germ l (fun n => (X n).left κ) = (germ l X).left κ := by simp only [left, germ_inter, germ_comap]
theorem germ_right : germ l (fun n => (X n).right κ) = (germ l X).right κ := germ_pi _
theorem germ_pow (X : I → L.Sub Unit) : germ l (fun n => (X n).pow κ) = (germ l X).pow κ := by simp only [pow, germ_inter, germ_comap]

theorem germ_tens (Y : I → L.Sub κ) : germ l (fun n => (X n).tens (Y n)) = (germ l X).tens (germ l Y) := by
  simp only [tens, germ_inf, germ_left, germ_right]

variable {k : Type} [Field k] [Module k L.M]

instance : Module k (Germs l L).M := inferInstanceAs (Module k (Germ l L.M))

omit [Finite ι] in
theorem smul_element (a : k) (x : I → ι → L.M) : a • element l x = element l (a • x) := rfl

omit [Finite κ] in
theorem act_element (f : Matrix κ ι k) (x : I → ι → L.M) : act f (element l x) = element l fun n => act f (x n) := by
  ext a
  let q : (I → L.M) →ₗ[k] (Germs l L).M := ⟨⟨Germ.ofFun (l := l), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (act_natural f (fun i n => x n i) q a).trans (congrArg q (funext fun n => ?_))
  exact (act_natural f (fun i n => x n i) (LinearMap.proj n) a).symm

variable [Linear k L]

theorem isGraph_germ (a : k) : IsGraph (germ l fun _ => scalar L a) (a • ·) := (column_surjective l).forall.2 fun x =>
  mem_germ.trans (by simp only [mem_scalar]; exact Germ.coe_eq.symm)

instance : Linear k (Germs l L) where
  graph a := ⟨_, isGraph_germ a⟩
  smul_mem a X := by
    obtain ⟨X, rfl⟩ := germ_surjective X
    rintro _ ⟨x, m, rfl⟩
    exact ⟨a • x, fun n _ => (X n).smul_mem a (m n trivial), rfl⟩

theorem germ_scalarMap (f : Matrix κ ι k) : germ l (fun n => (X n).scalarMap₂ f) = (germ l X).scalarMap₂ f :=
  Lin.Sub.ext (image_germGroup l (F := act (V := (Germs l L).M) f) (act_element f) fun _ _ => .rfl)

theorem germ_kcomap (f : Matrix ι κ k) : germ l (fun n => (X n).scalarComap f) = (germ l X).scalarComap f := germ_ext (by simp [act_element])

end GaussianFoundations.Points.Square
