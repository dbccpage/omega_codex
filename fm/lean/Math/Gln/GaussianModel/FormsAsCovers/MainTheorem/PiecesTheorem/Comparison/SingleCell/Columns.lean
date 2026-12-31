import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.ColumnGerm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.FoldedGermSpan

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda.Sites
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Model Model.Over Matrix NearSectionPair Hulls
open Grand.Limit (Divisors)
local notation "I" => ℕ × ℕ × ℕ
local notation "Cvx" => Grand.Limit.IsConvex
variable {F K Ω' P α β κ : Type} [OpField F] [OpField K] [OpField Ω'] [Divisors P] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ] {d : ℕ} {𝕏 : Model P d} {Y : 𝕏.Over}
  {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] [NeZero d] {E : Y.Sheaf H} {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => E.M} {B : Ground} {A : B.Tame tripleUltrafilter} {a b c o : Deg H} {U : Set Site}
  {N : Sites T A} {φ : F →ₒ Ω'} {W : Plane S φ T.reserved} {k : Deg H → ℕ} {R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (k a)} {J : Site ↪ Site}
local notation "Ω" => UltraPower (Ground.E B) tripleUltrafilter
local notation "𝐞" => emb (Up (Over.C Y)) (Up F)
local notation "𝓡" => Ground.SplitsAt.ring (Link.splits (Sites.toLink N))

set_option maxHeartbeats 1600000 in
theorem exists_columns [DecidableEq κ] (w : κ) {Φ : Up W.E →+* Ω} (comp : ∀ z, Φ (up W.j z) = N.Φ z) (row : Cvx a.1) {Z : Matrix (Fin (k a)) κ (Up W.E)} {X : Matrix (Fin (k a)) κ (Op A.L)}
    (val : X.map A.ι = ((R a row).U.map 𝐞).map N.Φ * Z.map Φ) (one : W.lift (R a row).one * Z = Z) (few : U.Countable) {𝒵} (stable : W.IsStable U 𝒵)
    (same : W.Matches (fun _ : Unit => (R a row).1.1) 𝒵 (Mx.img (Z.submatrix (·.2) id))) : ∃ (e : κ → κ → 𝓡) (x : _) (g : Germ W R (a := a) x), FormsAsCovers.Hall.IsUnits e ∧ g.Φ = Φ ∧
      replicateCol Unit (A.ι ∘ x) = X.map A.ι * replicateCol Unit (e w · |>.1) ∧ (∀ i j, Lies B.rowsᶜ (e i j).1 ∧ ∀ r c, Commute (e i j).1 (A.ι (X r c))) ∧
      ∃ V : Set Site, V.Countable ∧ ∀ U ⊇ V, Fibres.Finer.FibreRefinement.Unfolds g U (Fintype.card κ) (Mx.img (Z.submatrix (·.2) id)) := by
  obtain ⟨⟨V, count, on⟩, V', count', on'⟩ := And.intro (exists_lies fun r c => Z r c) (exists_lies fun r c => X r c)
  have : Nonempty κ := ⟨w⟩
  obtain ⟨c, V₀, units, small, apart, lies⟩ := FormsAsCovers.Hall.exists_units κ (Up Y.C) ((count.preimage T.free.injective).union (count'.preimage N.site.injective))
  let t (i j) := up W.j (𝐞 (QuaternionForms.move T.free (c i j)))
  have tu : FormsAsCovers.Hall.IsUnits t := ((units.map (moveHom T.free)).map (𝐞).toRingHom).map (up W.j).toRingHom
  have far (i j) : A.ι (N.κ (QuaternionForms.move N.site (c i j))) = (N.localConst (moveHom T.free (c i j))).1 := N.ι_κ _
  have off (i j) := N.κ.lies_iff.2 (lies_move N.site (lies i j))
  have comm (i j r l) : Commute (Z r l) (t i j) := (((on.apply r).apply l).apart ((up W.j).lies_iff.2 ((𝐞).lies_iff.2 (lies_move T.free (lies i j))))
    (Set.disjoint_image_right.2 (apart.mono_left Set.subset_union_left))).commute
  have each (i) : ∃ s : I → Y.Ring, (∀ q, s q ∈ Y.all.sec 0) ∧ Y.seq (QuaternionForms.move T.free s) = emb _ _ (QuaternionForms.move T.free (c i w)) := by
    obtain ⟨f, e⟩ := mk₃_surjective (c i w)
    choose f' e' using fun q => UltraPower.mk_surjective late (f q)
    refine ⟨(Y.const <| f' ·), fun q => by simpa using const_mem_sub (a := a) (f' q), ?_⟩
    rw [QuaternionForms.map_move (j := T.free) Y.seq fun g s => by rw [seq_apply, seq_apply, smul_mk₃]; exact congrArg _ (funext fun _ => fn_smul g _), QuaternionForms.map_move (j := T.free) (emb _ _) (map_smul _), ← e, seq_apply]
    exact congrArg _ (.trans (congrArg _ (funext fun q => by rw [fn_const, e'])) (emb_mk₃ _).symm)
  choose s mem const using each
  have fresh (i) := T.fresh_move (a := a + o) (b := a + o) Set.countable_empty (s := s i) (by simpa using mem i) (by simpa using! Grand.Limit.IsConvex.zero) (by simpa using Nominal.lies _)
  have key (u) : W.lift (NearSectionPair.pushMat (fun _ : Unit => (R a row).1.1) (fun _ : Unit => (R a row).1.1) fun _ _ => (fresh u).free.maps E.M) * Z.submatrix (fun r : Σ _ : Unit, Fin (k a) => r.2) id =
      of fun (r : Σ _ : Unit, Fin (k a)) l => Z r.2 l * t u w := Matrix.ext fun r l => by
    rw [of_apply, (comm ..).eq, ← congrFun₂ one r.2 l, mul_apply, mul_apply, Fintype.sum_sigma, Fintype.sum_unique, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => .trans (congrArg (· * _) ((congrArg (up W.j) (congrFun₂ ((sec_eq (R a row).1 (R a row).1 (fresh u).free).symm.trans
      (sec_const _ (fresh u).free (const u))) r.2 i)).trans (_root_.map_mul ..))) (mul_assoc ..)
  refine ⟨_, fun r => ∑ l, X r l * N.κ (QuaternionForms.move N.site (c w l)), ⟨row, Φ, comp, Z *ᵥ t w, ?_, U, few, _, stable.map (Plane.isLinear fun _ _ : Unit => fresh w), ?_⟩,
    (units.map (moveHom T.free)).map N.localConst, rfl, Matrix.ext fun r _ => (map_sum A.ι ..).trans (Finset.sum_congr rfl fun l _ => (_root_.map_mul ..).trans (congrArg _ (far ..))), fun i j =>
      far i j ▸ ⟨A.ι.lies_iff.2 ((off i j).mono ((Set.image_subset_range ..).trans N.range_site.le)), fun r l =>
        (((on'.apply r).apply l).apart (off i j) (Set.disjoint_image_right.2 (apart.mono_left Set.subset_union_right))).commute.symm.map A.ι⟩, V₀, small, fun U le =>
          ⟨κ, inferInstance, inferInstance, w, c, s, rfl, units, (lies · · |>.mono le), fun i => ⟨mem i, const i⟩, ?fix, ?sum⟩⟩
  case fix =>
    rintro v _ ⟨ξ, -, rfl⟩
    have wide (x) (a : Deg H) : Fibres.Finer.FibreRefinement.fixedSec T x ∈ Y.wideSec ↑(a - a) := by simpa using! NearSectionPair.emb_mem (T := T) (moveHom T.free x)
    rw [NearSectionPair.push_apply, Fintype.sum_unique, (fresh w).lim, show Y.seq _ = Fibres.Finer.FibreRefinement.fixedSec T (c w w) from const w, Free.act_act L (wide ..) (wide ..), ← _root_.map_mul, units.mul, if_pos rfl]
  case sum =>
    have e (i) : step W R row row (s i) * replicateCol Unit (fun r : Σ _ : Unit, Fin (k a) => (Z *ᵥ t w) r.2) = Z.submatrix (fun r : Σ _ : Unit, Fin (k a) => r.2) id * replicateCol Unit (t i) := by
      rw [step, Room.column_eq _ (fun _ : Unit => (R a row).1) fun _ => fresh i]
      refine (Matrix.mul_assoc _ (Z.submatrix (fun r : Σ _ : Unit, Fin (k a) => r.2) id) (replicateCol Unit (t w))).symm.trans ?_
      rw [key]; exact Matrix.ext fun _ _ => by simp [mul_apply, mul_assoc, tu.mul]
    simp only [← Mx.img_mul, e]
    refine le_antisymm ?_ (iSup_le fun _ => Mx.img_le_img.2 ⟨_, rfl⟩)
    rintro _ ⟨v, rfl⟩
    refine Set.mem_of_eq_of_mem (funext fun r => ?_) (Submodule.sum_mem_iSup fun i => LinearMap.mem_range_self _ fun _ : Unit => ∑ l, t l i * v l)
    change ∑ l, Z r.2 l * v l = (∑ i, (Z.submatrix (fun r : Σ _ : Unit, Fin (k a) => r.2) id * replicateCol Unit (t i)) *ᵥ fun _ : Unit => ∑ l, t l i * v l) r
    rw [show (∑ i, (Z.submatrix (fun r : Σ _ : Unit, Fin (k a) => r.2) id * replicateCol Unit (t i)) *ᵥ fun _ : Unit => ∑ l, t l i * v l) = Z.submatrix (fun r : Σ _ : Unit, Fin (k a) => r.2) id *ᵥ v by
      simp only [← mulVec_mulVec, ← mulVec_sum]
      exact congrArg _ (funext fun l => by simp [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc, tu.mul, ← Finset.sum_mul, tu.sum])]
    rfl
  · rw [show (A.ι ∘ fun r => ∑ l, X r l * N.κ (QuaternionForms.move N.site (c w l))) = X.map A.ι *ᵥ (Φ ∘ t w) from funext fun r => (map_sum A.ι ..).trans
      (Finset.sum_congr rfl fun l _ => (_root_.map_mul ..).trans (congrArg _ ((far ..).trans (comp _).symm))), mulVec_mulVec, val, ← Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, Row.inv,
      show ((R a row).P.map 𝐞).map N.Φ = (W.lift (R a row).one).map Φ from Matrix.ext fun _ _ => (comp _).symm, ← Matrix.map_mul, one]
    exact funext fun _ => (Φ.map_mulVec ..).symm
  convert same.map (fun _ : Unit => (R a row).1.1) fun _ _ => (fresh w).free.maps E.M using 1
  rw [← Mx.img_mul]
  refine .trans (b := Mx.img (of fun (r : Σ _ : Unit, Fin (k a)) l => Z r.2 l * t w w)) ?_ (congrArg _ (Matrix.ext fun r l => .symm ?_))
  · exact le_antisymm (Mx.img_le_img.2 ⟨replicateCol Unit (t w), Matrix.ext fun _ _ => by simp [mul_apply, mulVec, dotProduct, mul_assoc, tu.mul]⟩)
      (Mx.img_le_img.2 ⟨replicateRow Unit (t · w), Matrix.ext fun _ _ => by simp [mul_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc, tu.mul]⟩)
  exact congrFun₂ (key w) r l

end FormsAsCovers.Summit.Prime.Yoneda.Sites
