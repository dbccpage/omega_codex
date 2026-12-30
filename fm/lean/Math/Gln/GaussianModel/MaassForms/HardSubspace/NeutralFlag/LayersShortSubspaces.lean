import Gln.GaussianModel.Foundations.Cube.Centre.Layer
import Gln.GaussianModel.MaassForms.HardSubspace.NeutralFlag.SemistableTranspose
import Gln.GaussianModel.MaassForms.HardSubspace.NeutralFlag.ConstantLengths

noncomputable section
namespace Maass.HardSubspace₂.View
open Filter Topology GaussianFoundations GaussianFoundations.Cost GaussianFoundations.Cube.CubeVolumes GaussianFoundations.Cube.Space GaussianFoundations.Cube.Layer Maass.HardSubspace₂.View.Lat Maass.HardSubspace₂.View.Model
open GaussianFoundations.Cube (Layer Acts ofMat image const mem_const)

variable {K A s P : Type} [Field K] [Ring A] [Fintype s] [DecidableEq s] [Fintype P] {Φ : Coeffs K A} {T : Letters s} {v : P → AbsoluteValue K ℝ} {D : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ] {G : Given Φ T v D}

instance : Module (Matrix s s A) (Univ (Entry A s)) := .compHom (R := Entry A s) _ (θ (A := A) (s := s))

theorem def_base (X : κ → Lat G) : Def (fun _ : Unit => (base G).spot.order) (shorts A s) fun _ => sum X (base G).spot :=
  let ⟨μ, ν, a, b, p, t, hp, ht, h⟩ := def_sum X
  ⟨μ, ν, a, b, p, t, hp, ht, fun _ => h _⟩

omit [Fintype ι] [Fintype κ] in
theorem ofMat_short (f : Mat κ ι) (i k) : (ofMat (Matrix s s A) f).map θ i k ∈ shorts A s := by simp [ofMat]

omit [Fintype ι] in
theorem app_smul {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (f : Mat κ ι) (a : R) (x : κ → M) : f.app (a • x) = a • f.app x := by
  ext; simp only [← Cube.act_ofMat (R := ℤ), Cube.act_apply, Pi.smul_apply, Finset.smul_sum, smul_comm a]

namespace Centre
variable (c : Centre G) (i : ℕ × ℕ)

def layer : Layer (Matrix s s A) (Univ (Entry A s)) where
  M := ⟨((c.M.1 i.2).on (base G).spot).toAddSubmonoid, fun r _ => c.θ_mem i.2 r⟩
  N := ⟨((tw (eps i.1) (c.M.1 i.2)).on (base G).spot).toAddSubmonoid, by
    rintro r _ ⟨x, h, rfl⟩
    exact ⟨_, c.θ_mem i.2 r h, show pi A s (eps i.1) • θ r • x = θ r • pi A s (eps i.1) • x by rw [smul_smul, smul_smul, shift_comm _ (θ r)]⟩⟩
  le _ h := tw_le (c.M.1 i.2) (eps_pos _).le _ h

theorem lift_top : (c.layer i).lift ⊤ = sum (fun _ : ι => c.M.1 i.2) (base G).spot := by ext; rw [mem_lift_top, mem_box]; rfl
theorem lift_bot : (c.layer i).lift ⊥ = sum (fun _ : ι => tw (eps i.1) (c.M.1 i.2)) (base G).spot := by ext; rw [mem_lift_bot, mem_box]; rfl

theorem lift_map' (f : Matrix ι κ (Matrix s s A)) (X) : (c.layer i).lift (.map (Cube.act f) X) =
    ((c.layer i).lift X).map (act (f.map θ)) ⊔ sum (fun _ => tw (eps i.1) (c.M.1 i.2)) (base G).spot := by rw [lift_map, lift_bot]; rfl

theorem lift_comap' (f : Matrix ι κ (Matrix s s A)) (X) : (c.layer i).lift (.comap (Cube.act f) X) =
    sum (fun _ => c.M.1 i.2) (base G).spot ⊓ ((c.layer i).lift X).comap (act (f.map θ)) := by rw [lift_comap, lift_top]; rfl

theorem app_eq (f : Mat κ ι) : f.app = Cube.act (M := (c.layer i).W) (ofMat (Matrix s s A) f) := AddMonoidHom.ext (by simp)

def lin : Lin where
  M := (c.layer i).W
  IsSub X := (base G).spot.order.IsLat ((c.layer i).lift X)
  top {ι} _ := by have := Fintype.ofFinite ι; rw [lift_top]; exact isLat _ _
  inf {ι} _ _ _ h h' := by have := Fintype.ofFinite ι; rw [Layer.lift_inf]; exact h.inf h'
  map {ι κ} _ _ f _ h := by have := Fintype.ofFinite ι; have := Fintype.ofFinite κ; rw [app_eq, lift_map']; exact h.push (isLat _ _) _
  comap {ι κ} _ _ f _ h := by
    have := Fintype.ofFinite ι; have := Fintype.ofFinite κ; rw [app_eq, lift_comap']; exact (isLat _ _).pull h (Place.clear _ _)

instance : Module (Matrix s s A) (c.lin i).M := inferInstanceAs (Module _ (c.layer i).W)

instance : Acts (Matrix s s A) (c.lin i) where
  graph r := by
    let f : Matrix Unit (Unit ⊕ Unit) (Matrix s s A) := .of fun _ => Sum.elim (fun _ => r) fun _ => -1
    have h : (base G).spot.order.IsLat ((c.layer i).lift (.comap (Cube.act f) ⊥)) := by
      rw [lift_comap', lift_bot]; exact (isLat _ _).pull (isLat _ _) (Place.clear _ _)
    exact ⟨⟨.comap (Cube.act f) ⊥, h⟩, fun x => by simp [f, funext_iff, Cube.act_apply, add_neg_eq_zero]⟩

def size (X : AddSubgroup (ι → (c.layer i).W)) : ℝ :=
  (base G).measure.vol ((c.layer i).lift X) - (base G).measure.vol (sum (fun _ : ι => tw (eps i.1) (c.M.1 i.2)) (base G).spot)

theorem size_exact (f : Mat κ ι) (X : AddSubgroup (κ → (c.layer i).W)) (h : (base G).spot.order.IsLat ((c.layer i).lift X)) :
    c.size i (X ⊓ .comap f.app ⊥) + c.size i (X.map f.app) = c.size i X := by
  unfold size
  rw [app_eq, lift_map', Layer.lift_inf, lift_comap', ← inf_assoc, ← lift_top, ← Layer.lift_inf, inf_top_eq, lift_bot]
  have l := isLat (fun _ : ι => tw (eps i.1) (c.M.1 i.2)) (base G).spot
  linarith [(base G).measure.vol_exact h l _ (h.pull l (Place.clear _ ((ofMat (Matrix s s A) f).map θ))).thick]

theorem size_top : c.size i (⊤ : AddSubgroup (Unit → _)) = eps i.1 := by rw [size, lift_top, vol_one, vol_one]; simp

def prerank : Prerank (c.lin i) where
  rank {ι} _ X := letI := Fintype.ofFinite ι; c.size i X.group / eps i.1
  top := (div_eq_one_iff_eq (eps_pos _).ne').2 (by rw [Subsingleton.elim (Fintype.ofFinite Unit) PUnit.fintype]; exact c.size_top i)
  exact {ι κ} _ _ f X := by
    let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
    rw [← add_div]; exact congrArg (· / _) (c.size_exact i f X.group X.isSub)
  mono {ι} _ X Y h := by
    let _ := Fintype.ofFinite ι
    exact div_le_div_of_nonneg_right (sub_le_sub_right (Measure.vol_mono _ X.isSub Y.isSub (Layer.lift_mono h)) _) (eps_pos _).le

theorem rank_eq (X : (c.lin i).Sub ι) : (c.prerank i).rank X = c.size i X.group / eps i.1 := by
  exact congrArg (fun F : Fintype ι => (letI := F; c.size i X.group) / eps i.1) (Subsingleton.elim (Fintype.ofFinite ι) _)

theorem lift_top_layer (X : κ → Lat G) : (c.layer i).lift ((c.layer i).down (sum X (base G).spot)) =
    sum (fun k => X k ⊓ c.M.1 i.2 ⊔ tw (eps i.1) (c.M.1 i.2)) (base G).spot := by
  rw [lift_down, lift_top, lift_bot, ← box_inf, ← box_sup]; rfl

def top (X : Lat G) : (c.lin i).Sub Unit :=
  ⟨(c.layer i).down (sum (fun _ => X) (base G).spot), show (base G).spot.order.IsLat _ from c.lift_top_layer i (fun _ : Unit => X) ▸ isLat _ _⟩

theorem mem_top {X : Lat G} {x : Unit → (c.lin i).M} : x ∈ c.top i X ↔ ∃ y : (c.layer i).M, y.1 ∈ X.on (base G).spot ∧ (c.layer i).q y = x () :=
  ⟨fun ⟨y, h, e⟩ => ⟨y (), mem_box.1 h (), congrFun e ()⟩, fun ⟨y, h, e⟩ => ⟨fun _ => y, mem_box.2 fun _ => h, funext fun _ => e⟩⟩

theorem rank_top (X : Lat G) : (c.prerank i).rank (c.top i X) = (ex (tw (-eps i.1) X) (c.M.1 i.2) - ex X (c.M.1 i.2)) / eps i.1 := by
  rw [rank_eq, ← ex_tw_right]; congr 1
  refine (show c.size i ((c.layer i).down (sum (fun _ : Unit => X) (base G).spot)) = _ from ?_)
  rw [size, lift_top_layer, vol_one, vol_one, ← ex]; simp [ex_eq, inf_assoc, tw_le _ (eps_pos i.1).le]

theorem const_top (X : κ → Lat G) : (const fun k => c.top i (X k)).group = (c.layer i).down (sum X (base G).spot) := by
  ext x; rw [Lin.Sub.mem_group, mem_const]; simp only [mem_top, Classical.skolem]
  exact ⟨fun ⟨y, h⟩ => ⟨y, mem_box.2 fun k => (h k).1, funext fun k => (h k).2⟩, fun ⟨y, h, e⟩ => ⟨y, fun k => ⟨mem_box.1 h k, congrFun e k⟩⟩⟩

theorem rank_image (f : Matrix ι κ (Matrix s s A)) (X : κ → c.J) : (c.prerank i).rank (image f (const fun k => c.top i ((X k).1.1 i.2))) =
    c.approx none (f.map (AddMonoidAlgebra.single (-1))) X i.1 i.2 / eps i.1 := by
  have e := c.const_top i fun k => (X k).1.1 i.2
  have l := c.lift_map' i f ⊥
  rw [AddSubgroup.map_bot, lift_bot, lift_bot] at l
  rw [rank_eq]; congr 1
  refine (congrArg (fun Y : AddSubgroup (κ → (c.layer i).W) => c.size i (Y.map (Cube.act f))) e).trans ?_
  have m k : (X k).1.1 i.2 ⊓ c.M.1 i.2 = (X k).1.1 i.2 := inf_eq_left.2 ((X k).2 i.2)
  rw [size, lift_map', lift_top_layer]; simp only [m]
  rw [show sum (fun k => (X k).1.1 i.2 ⊔ tw (eps i.1) (c.M.1 i.2)) _ = sum (fun k => (X k).1.1 i.2) _ ⊔ sum (fun _ => tw (eps i.1) (c.M.1 i.2)) _ from box_sup ..,
    AddSubgroup.map_sup, sup_assoc, ← l, ← len, approx, map_single, place, len_eq, len_eq]
  congr 2; ext x; simp only [mem_kept, mem_tw, act_smul, mul_neg_one, Pi.smul_apply]

theorem top_sup {X Y : Lat G} (h : X ≤ c.M.1 i.2) (h' : Y ≤ c.M.1 i.2) : c.top i (X ⊔ Y) = c.top i X ⊔ c.top i Y := by
  have m {X Y : Lat G} (h : X ≤ Y) : c.top i X ≤ c.top i Y := fun _ hx => (c.mem_top i).2 (((c.mem_top i).1 hx).imp fun _ g => ⟨h _ g.1, g.2⟩)
  refine le_antisymm (fun x hx => ?_) (sup_le (m le_sup_left) (m le_sup_right))
  obtain ⟨y, hy, e⟩ := (c.mem_top i).1 hx; obtain ⟨a, ha, b, hb, g⟩ := AddSubgroup.mem_sup.1 hy
  exact Lin.Sub.mem_sup.2 ⟨fun _ => (c.layer i).q ⟨a, h _ ha⟩, (c.mem_top i).2 ⟨⟨a, h _ ha⟩, ha, rfl⟩,
    fun _ => (c.layer i).q ⟨b, h' _ hb⟩, (c.mem_top i).2 ⟨⟨b, h' _ hb⟩, hb, rfl⟩,
    funext fun _ => ((c.layer i).q.map_add _ _).symm.trans ((congrArg _ (Subtype.ext g)).trans e)⟩

variable {X N : Lat G}

theorem top_inf (h : tw (eps i.1) (c.M.1 i.2) ≤ N) : c.top i (X ⊓ N) = c.top i X ⊓ c.top i N := by
  ext x; simp only [Lin.Sub.mem_inf, mem_top]
  refine ⟨fun ⟨y, h, e⟩ => ⟨⟨y, h.1, e⟩, y, h.2, e⟩, fun ⟨⟨y, a, e⟩, z, b, f⟩ => ⟨y, ⟨a, ?_⟩, e⟩⟩
  have : y.1 - z.1 ∈ N.on _ := h _ ((c.layer i).q_eq_zero (x := y - z) |>.1 ((map_sub ..).trans (sub_eq_zero.2 (e.trans f.symm))))
  exact sub_add_cancel y.1 z.1 ▸ add_mem this b

theorem top_eq_top (h : c.M.1 i.2 ≤ X) : c.top i X = ⊤ := top_unique fun x _ =>
  let ⟨z, e⟩ := (c.layer i).q_surjective x
  (c.mem_top i).2 ⟨z (), h _ (z ()).2, congrFun e ()⟩

theorem top_eq_bot (h : X ≤ tw (eps i.1) (c.M.1 i.2)) : c.top i X = ⊥ := bot_unique fun _ m =>
  let ⟨_, a, e⟩ := (c.mem_top i).1 m
  Lin.Sub.mem_bot.2 (funext fun _ => e.symm.trans ((c.layer i).q_eq_zero.2 (h _ a)))

theorem rank_top_of_le (h : X ≤ c.M.1 i.2) : (c.prerank i).rank (c.top i X) = ex X (tw (eps i.1) (c.M.1 i.2)) / eps i.1 := by
  rw [rank_top, ex_of_le h, sub_zero, ex_tw_right]

theorem smul_mem_top {a : Matrix s s A} {e : ℝ} (h : term a 1 e ∈ rightOrder Φ T 1 (zero K) 1) (t : ℝ) :
    ∀ x ∈ c.top i (tw t (unit G)), a • x ∈ c.top i (tw (t - e) (unit G)) := fun x hx => by
  obtain ⟨z, hz, e⟩ := (c.mem_top i).1 hx
  refine (c.mem_top i).2 ⟨a • z, show θ a • z.1 ∈ _ from ?_, by rw [map_smul, e]; rfl⟩
  rw [mem_tw] at hz ⊢
  simpa [smul_smul, θ_apply, shift, sub_eq_add_neg] using (base G).spot.order.smul_mem h hz

def Over (X : AddSubgroup (ι → (c.layer i).W)) : Prop := Def (fun _ : Unit => (base G).spot.order) (shorts A s) fun _ => (c.layer i).lift X

theorem over_top : c.Over i (⊤ : AddSubgroup (ι → _)) := by rw [Over, lift_top]; exact def_base _

theorem over_down (X : κ → Lat G) : c.Over i ((c.layer i).down (sum X (base G).spot)) := by rw [Over, lift_top_layer]; exact def_base _

theorem thick_lift (X : AddSubgroup (ι → (c.layer i).W)) : (base G).spot.order.Thick ((c.layer i).lift X) :=
  .mono (by rw [lift_bot]; exact (isLat ..).thick) (lift_mono bot_le)

theorem over_inf {X Y : AddSubgroup (ι → (c.layer i).W)} (h : c.Over i X) (h' : c.Over i Y) : c.Over i (X ⊓ Y) := by
  rw [Over, Layer.lift_inf]; exact Def.inf h h' fun _ => c.thick_lift i Y

theorem over_map {X} (h : c.Over i X) {f : Matrix ι κ (Matrix s s A)} (hf : ∀ j k, f.map θ j k ∈ shorts A s) : c.Over i (X.map (Cube.act f)) := by
  rw [Over, lift_map']; exact Def.push h (def_base _) hf

theorem over_comap {X} (h : c.Over i X) (f : Mat κ ι) : c.Over i (X.comap f.app) := by
  rw [Over, app_eq, lift_comap']; exact (def_base _).pull h (fun _ => c.thick_lift i X) (ofMat_short f)

def short : Class (c.lin i) where
  Mem X := c.Over i X.group ∧ ∀ j k : s, ∀ x ∈ X, Matrix.single j k (1 : A) • x ∈ X
  top {ι} _ := have := Fintype.ofFinite ι; ⟨c.over_top i, by simp⟩
  inf {ι} _ X Y h h' := have := Fintype.ofFinite ι; ⟨c.over_inf i h.1 h'.1, fun j k x m => ⟨h.2 j k x m.1, h'.2 j k x m.2⟩⟩
  map {ι κ} _ _ f X h := by
    have := Fintype.ofFinite ι; have := Fintype.ofFinite κ; have := c.over_map i h.1 (ofMat_short f)
    rw [← app_eq] at this
    exact ⟨this, by rintro j k _ ⟨x, m, rfl⟩; exact ⟨_, h.2 j k x m, app_smul ..⟩⟩
  comap {ι κ} _ _ f X h := have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
    ⟨c.over_comap i h.1 f, fun j k x m => by rw [Lin.Sub.mem_comap, app_smul]; exact h.2 j k _ m⟩

theorem short_turn (X : Lat G) : c.short i (turn A s (c.top i X)) := by
  have := c.over_map i (c.over_down i fun _ => X) (f := exchange A s) fun _ _ => single_short _ _
  rw [← const_top] at this
  exact ⟨this, fun j k _ => single_mem_turn j k⟩

theorem exists_top {Z : (c.lin i).Sub Unit} (h : c.short i Z) : ∃ N, Fixed N ∧ tw (eps i.1) (c.M.1 i.2) ≤ N ∧ N ≤ c.M.1 i.2 ∧ c.top i N = Z := by
  obtain ⟨X, e⟩ := exists_lat (G := G) h.1 (Order.IsLat.thick Z.isSub)
  obtain ⟨H, f, l, u⟩ := exists_hull X
  have k : H.on (base G).spot = X.on (base G).spot := le_antisymm (u _ _ fun j k => by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, m, g⟩ := mem_lift.1 (e.le (mem_box.2 fun _ => hx))
    obtain rfl := congrFun g ()
    exact mem_box.1 (e.ge (mem_lift.2 ⟨Matrix.single j k (1 : A) • y, h.2 j k _ m, rfl⟩)) ()) (l _)
  refine ⟨H ⊓ c.M.1 i.2 ⊔ tw (eps i.1) (c.M.1 i.2), (f.inf (c.fixed _)).sup ((c.fixed _).tw _), le_sup_right,
    sup_le inf_le_right (tw_le _ (eps_pos _).le), Lin.Sub.ext fun x => ?_⟩
  have := congrArg (c.layer i).down (c.lift_top_layer i fun _ : Unit => H)
  rw [down_lift, sum, k] at this
  exact SetLike.ext_iff.1 (this.symm.trans ((congrArg _ e).trans (down_lift _))) x

end Centre
end Maass.HardSubspace₂.View
