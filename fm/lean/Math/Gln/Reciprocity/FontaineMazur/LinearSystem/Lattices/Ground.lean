import Gln.Reciprocity.FontaineMazur.LinearSystem.Lattices.BundleCompletion
import Gln.Reciprocity.FontaineMazur.LinearSystem.Lattices.ContinuousExtension

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.PreGround

variable {Λ : DepthSpace} {E : Bundle Λ} {C : PreGround Λ} (j : C.Completion E) (m : Move)

@[local fun_prop] private theorem continuous_deg {α : Type*} [TopologicalSpace α] {Y : α → E.Lat}
    (h : Continuous Y) (S : E.Sub) : Continuous fun a => (Y a).deg S := by
  unfold Bundle.Lat.deg; fun_prop

local macro "dense " h:term:max xs:(ppSpace colGt ident)* : tactic => do
  let steps ← xs.mapM fun x => `(tactic|
    refine DenseRange.induction_on $h $x
      (by first | exact isClosed_eq (by fun_prop) (by fun_prop) | exact isClosed_le (by fun_prop) (by fun_prop))
      fun $x => ?_)
  `(tactic| ($[$steps];*))

local macro "descend " j:term:max : tactic => `(tactic|
  simp only [moveSub_sub, moveLat_lat, mulLat_lat, ← map_sup ($j).lat, ← map_inf ($j).lat, ← map_sup ($j).sub,
    ← map_inf ($j).sub, ← ($j).lat_unit, ← ($j).lat_vadd, ← ($j).lat_cut, ($j).val_sub, ($j).val_lat, ($j).deg_sub,
    ($j).lat_deg, actBounded_coe, mulBounded_coe])

theorem image_congr {Y Z : C.Lat} (h : Y.1 = Z.1) : j.lat Y = j.lat Z := congrArg _ (Subtype.ext h)

include j in
theorem dim_completion : E.dim = 1 := by simpa using j.val_sub ⊤

include j in
theorem isNeutral_completion : E.IsNeutral where
  deg_top := by
    have : C.restrict ⊤ C.o = C.o := eq_of_forall_le_iff fun _ => by simp [C.le_restrict_iff]
    simpa [this] using j.deg_sub ⊤
  deg_nonpos h := by
    obtain ⟨T, rfl⟩ := j.finDeg_iff.1 h
    exact j.deg_sub T ▸ C.deg_nonpos T

theorem val_moveSub (S : E.Sub) : val (moveSub j m S) = val S := by
  dense (dense_image j) S; descend j; exact C.val_move m S

theorem finDeg_moveSub {S : E.Sub} (h : S.FinDeg) : (moveSub j m S).FinDeg := by
  obtain ⟨S, rfl⟩ := j.finDeg_iff.1 h
  exact moveSub_sub j m S ▸ finDeg_image j _

theorem deg_moveSub (Y : E.Lat) {S : E.Sub} (h : S.FinDeg) : (moveLat j m Y).deg (moveSub j m S) = Y.deg S := by
  obtain ⟨S, rfl⟩ := j.finDeg_iff.1 h
  dense j.denseRange_lat Y; descend j; rw [← C.act_restrict, C.deg_act]

theorem moveLat_o : moveLat j m E.o = E.o := by descend j; exact image_congr j (C.act_o m)

theorem mulLat_o (Y : E.Lat) : mulLat j Y E.o = moveLat j (.rename IndexRelabelling.even) Y := by
  dense j.denseRange_lat Y; descend j; exact image_congr j (C.mul_o _)

theorem deg_restrict_le_dist {Y : E.Lat} {S' S a} (h : SlopesLE Y.deg (j.sub S') (j.sub S) a) (Y' : C.Lat) (X)
    (lo : S' ≤ X) (hi : X ≤ S) :
    C.deg (C.restrict X Y') - C.deg (C.restrict S' Y') - a * (val X - val S') ≤ 2 * dist (j.lat Y') Y := by
  have := h.bound (finDeg_image j X) ((image_le_iff j).2 lo) ((image_le_iff j).2 hi)
  have near (T) := abs_le.1 ((j.lat Y').abs_vol_sub_vol_le Y (j.sub T))
  simp only [← j.lat_deg, Bundle.Lat.deg, j.val_sub] at this ⊢
  linarith [(near X).2, (near S').1]

def tensor : Tensor E E E where
  left := moveSub j (.rename IndexRelabelling.even)
  right := moveSub j (.rename IndexRelabelling.odd)
  val_inf S T := by dense (dense_image j) S T; descend j; exact C.val_inf S T
  lat := mulLat j
  lat_o := by rw [mulLat_o, moveLat_o]
  inf_lat X Y Z := by dense j.denseRange_lat X Y Z; descend j; exact image_congr j (C.inf_mul ..)
  lat_inf X Y Z := by dense j.denseRange_lat X Y Z; descend j; exact image_congr j (C.mul_inf ..)
  vadd_lat δ Y Z := by dense j.denseRange_lat Y Z; descend j; exact image_congr j (C.vadd_mul ..)
  lat_vadd δ Y Z := by dense j.denseRange_lat Y Z; descend j; exact image_congr j (C.mul_vadd ..)
  val_lat Y Z := by dense j.denseRange_lat Y Z; descend j; simp [dim_completion j, deg_mul_bounded]
  cut_left S X Y Z := by
    dense (dense_image j) S; dense j.denseRange_lat X Y Z; descend j
    exact image_congr j (by simp [restrict_even_mul, C.sup_mul])
  cut_right S X Y Z := by
    dense (dense_image j) S; dense j.denseRange_lat X Y Z; descend j
    exact image_congr j (by simp [restrict_odd_mul, C.mul_sup])
  finDeg_left := finDeg_moveSub j _
  finDeg_right := finDeg_moveSub j _
  lat_deg_inf Y Z S T hS hT := by
    obtain ⟨S, rfl⟩ := j.finDeg_iff.1 hS
    obtain ⟨T, rfl⟩ := j.finDeg_iff.1 hT
    dense j.denseRange_lat Y Z; descend j; exact C.deg_restrict_inf ..
  lat_deg_sup Y Z S T hS hT := by
    obtain ⟨S, rfl⟩ := j.finDeg_iff.1 hS
    obtain ⟨T, rfl⟩ := j.finDeg_iff.1 hT
    dense j.denseRange_lat Y Z; descend j; exact C.deg_restrict_sup ..
  lat_slopesLE {Y Z S' S T' T a b} hS hT := by
    obtain ⟨S', rfl⟩ := j.finDeg_iff.1 hS.finDeg_left
    obtain ⟨S, rfl⟩ := j.finDeg_iff.1 hS.finDeg_right
    obtain ⟨T', rfl⟩ := j.finDeg_iff.1 hT.finDeg_left
    obtain ⟨T, rfl⟩ := j.finDeg_iff.1 hT.finDeg_right
    have leS := (image_le_iff j).1 hS.le
    have leT := (image_le_iff j).1 hT.le
    descend j
    refine ⟨(image_le_iff j).2 (sup_le (inf_le_inf_right _ (OrderHomClass.mono _ leS))
      (inf_le_inf_left _ (OrderHomClass.mono _ leT))), finDeg_image j _, finDeg_image j _, fun hX lo hi => ?_⟩
    obtain ⟨X, rfl⟩ := j.finDeg_iff.1 hX
    have key (Y' Z') := C.deg_restrict_le Y' Z' leS leT (deg_restrict_le_dist j hS Y') (deg_restrict_le_dist j hT Z')
      ((image_le_iff j).1 lo) ((image_le_iff j).1 hi)
    generalize (_ ⊔ _ : C.Sub) = U at key ⊢
    suffices ∀ Y' Z', (mulLat j Y' Z').deg (j.sub X) - (mulLat j Y' Z').deg (j.sub U) - (a + b) * (val X - val U) ≤
        (val T - val T') * (2 * dist Y' Y) + (val S - val S') * (2 * dist Z' Z) by
      simpa [j.val_sub] using this Y Z
    intro Y' Z'
    dense j.denseRange_lat Y' Z'; descend j; exact key Y' Z'

theorem exists_trans_eq_even (f : ℕ ↪ ℕ) : ∃ g, f.trans g = IndexRelabelling.even := by
  have cases (n) : (∃ k, f k = n ∧ Function.extend f IndexRelabelling.even IndexRelabelling.odd n = 2 * k) ∨
      Function.extend f IndexRelabelling.even IndexRelabelling.odd n = 2 * n + 1 := by
    by_cases h : ∃ k, f k = n
    · obtain ⟨k, rfl⟩ := h
      exact .inl ⟨k, rfl, f.injective.extend_apply ..⟩
    · exact .inr (Function.extend_apply' _ _ _ h)
  refine ⟨⟨Function.extend f IndexRelabelling.even IndexRelabelling.odd, fun a b eq => ?_⟩,
    DFunLike.ext _ _ (f.injective.extend_apply IndexRelabelling.even IndexRelabelling.odd)⟩
  obtain ⟨k, rfl, ha⟩ | ha := cases a <;> obtain ⟨l, rfl, hb⟩ | hb := cases b <;>
    first | omega | exact congrArg f (by omega)

theorem slopesLE_move {Y : E.Lat} {S' S a} (h : SlopesLE Y.deg S' S a) :
    SlopesLE (moveLat j m Y).deg (moveSub j m S') (moveSub j m S) a := by
  obtain ⟨n, k⟩ : ∃ n, SlopesLE (moveLat j n (moveLat j m Y)).deg (moveSub j n (moveSub j m S'))
      (moveSub j n (moveSub j m S)) a := by
    have sub := moveSub_laws j
    have lat := moveLat_laws j
    obtain f | g := m
    · obtain ⟨g, eq⟩ := exists_trans_eq_even f
      have whole : SlopesLE E.o.deg ⊥ ⊤ 0 := ⟨bot_le, .bot, .top, fun hX _ _ => by
        simpa [Bundle.Lat.deg] using (isNeutral_completion j).deg_nonpos hX⟩
      exact ⟨.rename g, by
        simpa [sub.rename_rename, lat.rename_rename, eq, tensor, mulLat_o] using (tensor j).lat_slopesLE h whole⟩
    · exact ⟨.perm g⁻¹, by simpa only [sub.perm_perm, lat.perm_perm, inv_mul_cancel, sub.perm_one, lat.perm_one]⟩
  have fin := finDeg_moveSub j m h.finDeg_left
  refine ⟨OrderHomClass.mono _ h.le, fin, finDeg_moveSub j m h.finDeg_right, fun hX lo hi => ?_⟩
  simpa only [deg_moveSub j n _ hX, deg_moveSub j n _ fin, val_moveSub] using
    k.bound (finDeg_moveSub j n hX) (OrderHomClass.mono _ lo) (OrderHomClass.mono _ hi)

def embedding : Embedding E E where
  sub := moveSub j m
  lat :=
    { toFun := moveLat j m
      map_sup' Y Z := by dense j.denseRange_lat Y Z; descend j; exact image_congr j (map_sup (C.act m) ..)
      map_inf' Y Z := by dense j.denseRange_lat Y Z; descend j; exact image_congr j (map_inf (C.act m) ..) }
  val_sub := val_moveSub j m
  val_lat Y := by
    change val (moveLat j m Y) = _
    dense j.denseRange_lat Y; descend j; exact C.deg_act ..
  lat_o := moveLat_o j m
  lat_vadd δ Y := by
    change moveLat j m _ = δ +ᵥ moveLat j m Y
    dense j.denseRange_lat Y; descend j; exact image_congr j (C.act_vadd ..)
  lat_cut S Y Z := by
    change moveLat j m _ = (moveSub j m S).cut (moveLat j m Y) (moveLat j m Z)
    dense (dense_image j) S; dense j.denseRange_lat Y Z; descend j
    exact image_congr j (by simp [C.act_restrict])
  finDeg_sub := finDeg_moveSub j m
  deg_sub h := by simpa [moveLat_o, Bundle.Lat.deg] using deg_moveSub j m E.o h
  lat_slopesLE := slopesLE_move j m

theorem embedding_lat (Y) : (embedding j m).lat Y = moveLat j m Y := rfl

theorem tensor_lat : (tensor j).lat = mulLat j := rfl

private theorem embedding_ext {e f : Embedding E E} (sub : ∀ S, e.sub S = f.sub S) (lat : ∀ Y, e.lat Y = f.lat Y) :
    e = f := Embedding.ext (DFunLike.ext _ _ sub) (DFunLike.ext _ _ lat)

def ground : Ground Λ where
  toBundle := E
  isNeutral := isNeutral_completion j
  dim_eq := dim_completion j
  rename f := embedding j (.rename f)
  rename_refl := embedding_ext (moveSub_laws j).rename_refl (moveLat_laws j).rename_refl
  rename_trans f g := .symm <| embedding_ext ((moveSub_laws j).rename_rename f g) ((moveLat_laws j).rename_rename f g)
  tensor := tensor j
  left_eq := rfl
  right_eq := rfl
  lat_unit := mulLat_o j
  lat_natural h k Y Z := by
    simp only [embedding_lat, tensor_lat]
    dense j.denseRange_lat Y Z; descend j; exact image_congr j (C.mul_natural h k ..)
  lat_comm h k Y Z := by
    simp only [embedding_lat, tensor_lat]
    dense j.denseRange_lat Y Z; descend j; exact image_congr j (C.mul_comm h k ..)
  lat_assoc h k l X Y Z := by
    simp only [embedding_lat, tensor_lat]
    dense j.denseRange_lat X Y Z; descend j; exact image_congr j (C.mul_assoc h k l ..)
  exists_constants n pos :=
    let ⟨c, h⟩ := C.exists_constants n pos
    ⟨j.sub.comp c, fun V => ⟨(j.val_sub _).trans (h V).1, finDeg_image j _, (h V).2.trans (j.deg_sub _).ge⟩⟩

theorem perm_mulLat (g) (Y Z : E.Lat) :
    moveLat j (.perm (pushPerm IndexRelabelling.even g)) (mulLat j Y Z) = mulLat j (moveLat j (.perm g) Y) Z := by
  dense j.denseRange_lat Y Z; descend j; exact image_congr j (C.perm_mul ..)

instance perms : (ground j).Perms where
  perm g := embedding j (.perm g)
  perm_one := embedding_ext (moveSub_laws j).perm_one (moveLat_laws j).perm_one
  perm_mul g k := .symm <| embedding_ext ((moveSub_laws j).perm_perm g k) ((moveLat_laws j).perm_perm g k)
  perm_trans_rename f g := embedding_ext ((moveSub_laws j).rename_perm f g) ((moveLat_laws j).rename_perm f g)
  perm_right := (moveSub_laws j).perm_odd
  perm_lat := perm_mulLat j

end FontaineMazurTheory.PreGround

theorem FontaineMazurTheory.PreGround.exists_ground {Λ : DepthSpace} (C : PreGround Λ) :
    ∃ (G : Ground Λ) (_ : G.Perms) (j : C.Completion G.toBundle),
      (∀ f T, j.sub (C.move (.rename f) T) = (G.rename f).sub (j.sub T)) ∧
      ∀ g T, j.sub (C.move (.perm g) T) = (Ground.Perms.perm (G := G) g).sub (j.sub T) :=
  let ⟨_, ⟨j⟩⟩ := C.exists_completion
  ⟨ground j, perms j, j, fun _ T => (moveSub_sub j _ T).symm, fun _ T => (moveSub_sub j _ T).symm⟩
