import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.KoszulRegularityIndependence

noncomputable section
namespace FormsAsCovers.Summit.Near
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit Model Matrix Finset RamanujanBound Tests.Filtration
open scoped Classical

variable {P K L A α β γ : Type} [Divisors P] [OpField K] [OpField L] [Ring A] {d : ℕ} {H : (convex P).Convex} {F : Tests.Filtration (convex P) d A} {n m : Deg H → ℕ}
  {R : Matrices F K n} {Z : ∀ a, Submodule Kᵐᵒᵖ (Fin (n a) → K)} {a b g g' : Deg H} {s t : A}

local notation "𝐡" => Tests.Space.polar H

theorem img_le_iff [Fintype β] [Fintype γ] {U : Matrix α β K} {V : Matrix α γ K} : Mx.img U ≤ Mx.img V ↔ ∃ C : Matrix γ β K, V * C = U := ⟨fun l => by
  choose C e using fun j => l ⟨Pi.single j 1, mulVec_single_one U j⟩
  exact ⟨.of fun i j => C j i, Matrix.ext fun i j => congrFun (e j) i⟩, by rintro ⟨C, rfl⟩ _ ⟨v, rfl⟩; exact ⟨C *ᵥ v, mulVec_mulVec ..⟩⟩

theorem map_ker_le [Fintype α] [Fintype β] (ψ : K →+* L) {f g : (α → K) →ₗ[Kᵐᵒᵖ] β → K} {f' g' : (α → L) →ₗ[Lᵐᵒᵖ] β → L} (p : ∀ v, f' (ψ ∘ v) = ψ ∘ f v)
    (q : ∀ v, g' (ψ ∘ v) = ψ ∘ g v) (h : ∀ v, f v = 0 → ∃ w, f w = g v) (v) (z : f' v = 0) : ∃ w, f' w = g' v := by
  have mat {f : (α → K) →ₗ[Kᵐᵒᵖ] β → K} {f' : (α → L) →ₗ[Lᵐᵒᵖ] β → L} (p : ∀ v, f' (ψ ∘ v) = ψ ∘ f v) : ∃ B, f = Mx.lin B ∧ f' = Mx.lin (B.map ψ) := by
    obtain ⟨⟨B, e⟩, B', k⟩ := And.intro (exists_lin f) (exists_lin f')
    obtain rfl : B' = B.map ψ := Matrix.ext fun i j => by simpa [← e, ← k, mulVec, dotProduct, Pi.single_apply] using congrFun (p (Pi.single j 1)) i
    exact ⟨B, (LinearMap.ext e).symm, (LinearMap.ext k).symm⟩
  obtain ⟨⟨B, rfl, rfl⟩, W, rfl, rfl⟩ := And.intro (mat p) (mat q)
  obtain ⟨Q, reg, -⟩ := Mx.regular B
  obtain ⟨C, e⟩ := (img_le_iff (U := W - W * Q * B) (V := B)).1 <| by
    rintro _ ⟨v, rfl⟩; simpa [mulVec_sub, sub_mulVec, Matrix.mul_assoc] using! h (v - (Q * B) *ᵥ v) (by simp [mulVec_sub, ← Matrix.mul_assoc, reg])
  refine ⟨C.map ψ *ᵥ v, ?_⟩
  rw [Mx.lin_apply, mulVec_mulVec, ← Matrix.map_mul, e, Matrix.map_sub _ (map_sub ψ), sub_mulVec, Matrix.map_mul, ← mulVec_mulVec, show B.map ψ *ᵥ v = 0 from z]; simp

def spanning (g : Deg H) (W : ∀ a, Matrix (Fin (n a)) (Fin (m a)) K) :
    ((Σ T : Finset (Fin (d + 1)), Fin (m (g + #T • 𝐡))) → K) →ₗ[Kᵐᵒᵖ] ∀ T : Finset (Fin (d + 1)), Fin (n (g + #T • 𝐡)) → K :=
  .pi fun T => Mx.lin (W _) ∘ₗ .funLeft Kᵐᵒᵖ K (⟨T, ·⟩)

theorem spanning_apply (W : ∀ a, Matrix (Fin (n a)) (Fin (m a)) K) (v T) : spanning (d := d) g W v T = W _ *ᵥ fun j => v ⟨T, j⟩ := rfl

theorem map_ker_le' [Fintype α] [Fintype β] {k : β → ℕ} (ψ : K →+* L) {f g : (α → K) →ₗ[Kᵐᵒᵖ] ∀ T, Fin (k T) → K} {f' g' : (α → L) →ₗ[Lᵐᵒᵖ] ∀ T, Fin (k T) → L}
    (p : ∀ v T i, f' (ψ ∘ v) T i = ψ (f v T i)) (q : ∀ v T i, g' (ψ ∘ v) T i = ψ (g v T i)) (h : ∀ v, f v = 0 → ∃ w, f w = g v) (v) (z : f' v = 0) : ∃ w, f' w = g' v :=
  let flat (K : Type) [OpField K] := (LinearEquiv.piCurry Kᵐᵒᵖ fun T (_ : Fin (k T)) => K).symm
  (map_ker_le ψ (f := (flat K).toLinearMap ∘ₗ f) (g := (flat K).toLinearMap ∘ₗ g) (f' := (flat L).toLinearMap ∘ₗ f') (g' := (flat L).toLinearMap ∘ₗ g')
    (fun v => funext fun _ => p v _ _) (fun v => funext fun _ => q v _ _) (fun v z => (h v ((flat K).map_eq_zero_iff.1 z)).imp fun _ => congrArg (flat K)) v
    ((flat L).map_eq_zero_iff.2 z)).imp fun _ e => (flat L).injective e

theorem ExactOn.map {x : Fin (d + 1) → ∀ a b, Matrix (Fin (n b)) (Fin (n a)) K} {W : ∀ a, Matrix (Fin (n a)) (Fin (m a)) K} (h : ExactOn x (Mx.img <| W ·)) (ψ : K →+* L) :
    ExactOn (fun i a b => (x i a b).map ψ) fun a => Mx.img ((W a).map ψ) := fun g convex c mem z => by
  have same v T i : spanning (d := d) g (fun a => (W a).map ψ) (ψ ∘ v) T i = ψ (spanning g W v T i) := by rw [spanning_apply, spanning_apply, ψ.map_mulVec]; rfl
  choose v e using mem
  obtain rfl : spanning g (fun a => (W a).map ψ) (fun p => v p.1 p.2) = c := funext e
  obtain ⟨w, e⟩ := map_ker_le' ψ (f := koszulOf x g ∘ₗ spanning g W) (f' := koszulOf (fun i a b => (x i a b).map ψ) g ∘ₗ spanning g fun a => (W a).map ψ)
    (fun v T i => by
      simp only [LinearMap.comp_apply, koszulOf_apply, Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul, mulVec, dotProduct, same, map_mul, map_apply])
    same (fun v z => by
      obtain ⟨b, m, e⟩ := h g convex (spanning g W v) (fun _ => ⟨_, (spanning_apply ..).symm⟩) z
      choose w k using m
      exact ⟨fun p => w p.1 p.2, (congrArg (koszulOf x g) (funext k)).trans e⟩) _ z
  exact ⟨spanning g (fun a => (W a).map ψ) w, fun T => ⟨_, (spanning_apply (fun a => (W a).map ψ) w T).symm⟩, e⟩

theorem ExactOn.congr {x y : Fin (d + 1) → ∀ a b, Matrix (Fin (n b)) (Fin (n a)) K} (h : ExactOn x Z) (e : ∀ i a, x i a (a + 𝐡) = y i a (a + 𝐡)) : ExactOn y Z := by
  have : koszulOf x = koszulOf y := funext fun g => congrArg LinearMap.pi (funext fun T => sum_congr rfl fun i m => by
    rw [show g + #T • 𝐡 = g + #(T.erase i) • 𝐡 + 𝐡 by rw [add_assoc, ← succ_nsmul, card_erase_add_one m], e])
  rwa [ExactOn, ← this]

theorem Keeps.img_iff {W : ∀ a, Matrix (Fin (n a)) (Fin (m a)) K} : Keeps R (Mx.img <| W ·) ↔ (∀ a : Deg H, IsConvex a.1 → R.act a a 1 * W a = W a) ∧
    ∀ (a b : Deg H) s, IsConvex a.1 → IsConvex b.1 → s ∈ F.sec ↑(b - a) → ∃ C : Matrix (Fin (m b)) (Fin (m a)) K, W b * C = R.act a b s * W a :=
  ⟨fun h => ⟨fun _ c => mulVec_ext fun v => (mulVec_mulVec ..).symm.trans (h.one c ⟨v, rfl⟩), fun _ _ _ p q m => img_le_iff.1 <| by
    rintro _ ⟨v, rfl⟩; simpa using h.mem p q m ⟨v, rfl⟩⟩, fun h => ⟨by rintro a _ c ⟨v, rfl⟩; simp [h.1 a c], by
      rintro a b s _ p q m ⟨v, rfl⟩; exact img_le_iff.2 (h.2 a b s p q m) ⟨v, by simp⟩⟩⟩

theorem IsPiece.map [F.IsWhole] {W : ∀ a, Matrix (Fin (n a)) (Fin (m a)) K} (h : IsPiece R (Mx.img <| W ·)) (ψ : K →+* L) : IsPiece (R.map ψ.toNonUnitalRingHom) fun a => Mx.img ((W a).map ψ) :=
  have k := Keeps.img_iff.1 h.toKeeps
  ⟨Keeps.img_iff.2 ⟨fun a c => (Matrix.map_mul (f := ψ)).symm.trans (congrArg (Matrix.map · ψ) (k.1 a c)),
    fun a b s p q m => let ⟨C, e⟩ := k.2 a b s p q m; ⟨C.map ψ, by rw [← Matrix.map_mul, e, Matrix.map_mul]; rfl⟩⟩, h.exact.map ψ⟩

variable (R) in
def total (g : Deg H) (s : A) : Module.End Kᵐᵒᵖ (Π₀ a, Fin (n a) → K) := DFinsupp.lsum ℕ fun a => DFinsupp.lsingle (a + g) ∘ₗ Mx.lin (R.act a (a + g) s)

theorem total_single (e : a + g = b) (v) : total R g s (.single a v) = .single b (R.act a b s *ᵥ v) := by subst e; exact DFinsupp.lsum_single ..

theorem total_mul (p : s ∈ F.sec g) (q : t ∈ F.sec g') : total R g' t * total R g s = total R (g + g') (t * s) := DFinsupp.lhom_ext fun a v => by
  rw [Module.End.mul_apply, total_single rfl, total_single rfl, total_single (add_assoc ..).symm, mulVec_mulVec, R.mul] <;> rwa [add_sub_cancel_left]

theorem total_pow (p : s ∈ F.sec g) (l : ℕ) : total R g s ^ (l + 1) = total R ((l + 1) • g) (s ^ (l + 1)) := by
  induction l with
  | zero => simp
  | succ l ih => rw [pow_succ, ih, total_mul (g' := (l + 1) • g) p (SetLike.pow_mem_graded (A := F.part H) (i := g) (l + 1) p), ← pow_succ, ← succ_nsmul']

theorem total_sum [Fintype α] {s : α → A} (p : ∀ i, s i ∈ F.sec g) : total R g (∑ i, s i) = ∑ i, total R g (s i) := by
  simpa only [AddMonoidHom.mk'_apply, AddSubmonoidClass.coe_finsetSum] using map_sum (AddMonoidHom.mk' (fun s : F.sec g => total R g s) fun s t => DFinsupp.lhom_ext fun a v => by
    simp only [LinearMap.add_apply, total_single rfl, AddSubgroup.coe_add, ← DFinsupp.single_add, ← add_mulVec]
    rw [R.add] <;> rw [add_sub_cancel_left]; exacts [s.2, t.2]) (fun i => ⟨_, p i⟩) univ

theorem ray_convex (c : IsConvex g.1) (k : ℕ) : IsConvex (g + k • 𝐡).1 := (convex P).Convex.add_mem c (nsmul_mem H.2 k)

set_option maxHeartbeats 600000 in
theorem ExactOn.change (k : Keeps R Z) {x y : Fin (d + 1) → Subring.center A} (mx : ∀ i, (x i).1 ∈ F.sec 𝐡) (my : ∀ i, (y i).1 ∈ F.sec 𝐡)
    (span : ∀ j, ∃ b : _ → A, (∀ i, b i ∈ F.sec ↑(d • 𝐡)) ∧ ∑ i, x i * b i = (y j).1 ^ (d + 1)) (h : ExactOn (fun i a b => R.act a b (y i)) Z) :
    ExactOn (fun i a b => R.act a b (x i)) Z := fun g convex c mem z => by
  let E := Subring.centralizer {e | ∃ z : Subring.center A, z.1 ∈ F.sec 𝐡 ∧ total R 𝐡 z = e}
  have all {g s} (m : s ∈ F.sec g.1) : total R g s ∈ E := by
    rintro _ ⟨z, p, rfl⟩; rw [total_mul m p, total_mul p m, add_comm, Subring.mem_center_iff.1 z.2]
  let cen {z : Subring.center A} (m : z.1 ∈ F.sec 𝐡) : Subring.center E := ⟨⟨_, all m⟩, Subring.mem_center_iff.2 fun e => Subtype.ext (e.2 _ ⟨z, m, rfl⟩).symm⟩
  let act : Module (Subring.center E) (Π₀ a, Fin (n a) → K) := .compHom _ (E.subtype.comp (Subring.subtype _))
  let V a := (Z a).map (DFinsupp.lsingle (R := Kᵐᵒᵖ) (M := fun a => Fin (n a) → K) a)
  have takes {a b u : Deg H} {s v} (m : s ∈ F.sec u) (p : IsConvex a.1) (q : IsConvex b.1) (e : a + u = b) : v ∈ V a → total R u s v ∈ V b := by
    rintro ⟨v, i, rfl⟩; exact ⟨_, k.mem p q (by rwa [← e, add_sub_cancel_left]) i, (total_single e v).symm⟩
  have diff {x : Fin (d + 1) → Subring.center A} (m : ∀ i, (x i).1 ∈ F.sec 𝐡) g c T :
      Koszul.d (cen <| m ·) (fun T => DFinsupp.single (β := fun a => Fin (n a) → K) _ (c T)) T = .single _ (koszulOf (fun i a b => R.act a b (x i)) g c T) := by
    rw [koszulOf_apply, ← DFinsupp.singleAddHom_apply, map_sum]
    exact sum_congr rfl fun i m => (congrArg _ (total_single (by rw [add_assoc, ← succ_nsmul, card_erase_add_one m]) _)).trans
      ((DFinsupp.singleAddHom (fun a => Fin (n a) → K) _).map_zsmul ..).symm
  have ray a k := ray_convex (ray_convex convex a) k
  have := @exact_change Kᵐᵒᵖ _ _ _ _ _ _ _ _ act (@SMulCommClass.mk _ _ _ act.toSMul _ fun e => e.1.1.map_smul) _ _ _ _ (fun a k => V (g + a • 𝐡 + k • 𝐡)) (cen <| mx ·) (cen <| my ·)
    (fun k a _ c m z => ?_) (fun a i k _ => takes (mx i) (ray ..) (ray ..) (by module)) (fun k j a _ => takes (my j) (ray ..) (ray ..) (by module)) (fun j => ?_)
    (fun T => .single _ (c T)) (fun T => by rw [zero_smul, add_zero]; exact ⟨_, mem T, rfl⟩) (funext fun T => by rw [diff mx, z]; exact DFinsupp.single_zero _)
  · simp only [zero_smul, add_zero] at this
    obtain ⟨b, m, e⟩ := this
    choose v m k using m
    exact ⟨v, m, funext fun T => DFinsupp.single_injective ((diff mx g v T).symm.trans (congrFun ((congrArg _ (funext k)).trans e) T))⟩
  · simp only [show ∀ l : ℕ, g + (a + l) • 𝐡 + k • 𝐡 = g + a • 𝐡 + k • 𝐡 + l • 𝐡 from fun _ => by module] at m ⊢
    choose v m e using m
    obtain rfl := funext e
    obtain ⟨b, l, rfl⟩ := h _ (ray a k) v m (funext fun T => DFinsupp.single_eq_zero.1 ((diff my _ v T).symm.trans (z T)))
    exact ⟨_, fun T => ⟨_, l T, rfl⟩, fun T => sub_eq_zero.2 (diff my _ b T).symm⟩
  obtain ⟨b, m, e⟩ := span j
  have sum : ∑ i, total R 𝐡 (x i) * total R (d • 𝐡) (b i) = total R 𝐡 (y j) ^ (d + 1) := by
    rw [total_pow (g := 𝐡) (my j), ← e, total_sum fun i => by rw [succ_nsmul']; exact F.mul (mx i) (m i)]
    exact sum_congr rfl fun i _ => by rw [total_mul (g' := 𝐡) (m i) (mx i), succ_nsmul]
  exact ⟨d + 1, fun i => ⟨(total R (d • 𝐡) (b i)).toAddHom, fun e v => congr($(Subring.mem_center_iff.1 e.2 ⟨_, all (m i)⟩).1 v)⟩,
    fun i a k _ => takes (m i) (ray ..) (ray ..) (by module), fun v => (LinearMap.sum_apply ..).symm.trans congr($sum v)⟩

variable [F.IsWhole] (one : ∀ a, ∀ v ∈ Z a, R.act a a 1 *ᵥ v = v) (mem : ∀ a b : Deg H, ∀ s ∈ F.sec ↑(b - a), ∀ v ∈ Z a, R.act a b s *ᵥ v ∈ Z b)

def submodule : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ) := .mk' (fun a => .of _ (Z a))
  (fun a b x m => ModuleCat.ofHom ((Mx.lin (R.act a b (F.value x))).restrict (mem a b _ (value_mem m))))
  (fun _ _ _ _ p q => by ext : 3; simp [R.add (value_mem p) (value_mem q), add_mulVec]; try rfl) (fun a _ => by ext v : 3; simpa using one a v v.2)
  fun _ _ _ _ _ p q _ => by
    ext v : 3; exact (congrArg (· *ᵥ v.1) ((congrArg _ (map_mul ..)).trans (R.mul (value_mem p) (value_mem q)).symm)).trans (mulVec_mulVec ..).symm

theorem exactOn_iff : ExactOn (coordinates R) Z ↔ ∀ g : Deg H, IsConvex g.1 → (F.axes H).Good (submodule one mem) g := by
  have val g v T : (koszul (F.axes H) (submodule one mem) (g + #· • (F.axes H).h) v T).1 = koszulOf (coordinates R) g (v · |>.1) T := by
    refine (congrArg Subtype.val (koszul_apply ..)).trans ((Submodule.coe_sum ..).trans (.trans (sum_congr rfl fun i m => ?_) (koszulOf_apply ..).symm))
    have : (F.axes H).x i ∈ F.deg H (g + #T • (F.axes H).h - (g + #(T.erase i) • (F.axes H).h)) := by
      rw [← card_erase_add_one m, succ_nsmul, ← add_assoc, add_sub_cancel_left]; exact (F.axes H).mem i
    unfold submodule; rw [GrMod.mk'_act this]; rfl
  refine ⟨fun h g c => ?_, fun h g c v m z => ?_⟩
  · simpa using (good_iff_exact (M := submodule one mem) (𝔸 := F.axes H) (g := g)).2 (fun k v => ⟨fun z =>
      let ⟨b, m, e⟩ := h _ (ray_convex c k) (v · |>.1) (v · |>.2) (funext fun T => (val _ v T).symm.trans congr(($z T).1))
      ⟨fun T => ⟨b T, m T⟩, funext fun T => Subtype.ext ((val ..).trans (congrFun e T))⟩, by rintro ⟨v, rfl⟩; exact koszul_koszul v⟩) 0
  obtain ⟨b, e⟩ := (isExactAt_of_good (𝔸 := F.axes H) H.2 h c fun T => ⟨v T, m T⟩).1 (funext fun T => Subtype.ext ((val ..).trans (congrFun z T)))
  exact ⟨(b · |>.1), (b · |>.2), funext fun T => (val g b T).symm.trans congr(($e T).1)⟩

theorem IsPiece.exists_hilbert [FineAxes (F.axes H)] [Algebra ℚ K] (h : IsPiece R Z) : ∃ χ : PolyFun (Deg H), ∀ g : Deg H, IsConvex g.1 → χ g = (Rk (Z g) ⊥).toReal := by
  let V a := (Mx.lin (R.act a a 1)).eqLocus .id ⊓ ⨅ (b : Deg H) (_ : IsConvex b.1) (s ∈ F.sec ↑(b - a)), (Z b).comap (Mx.lin (R.act a b s))
  have iff {a v} : v ∈ V a ↔ R.act a a 1 *ᵥ v = v ∧ ∀ b : Deg H, IsConvex b.1 → ∀ s ∈ F.sec ↑(b - a), R.act a b s *ᵥ v ∈ Z b := by
    simp only [V, Submodule.mem_inf, Submodule.mem_iInf]; rfl
  have same {a : Deg H} (c : IsConvex a.1) : V a = Z a := Submodule.ext fun v =>
    iff.trans ⟨fun k => k.1 ▸ k.2 a c 1 (F.one_mem_sub a), fun m => ⟨h.one c m, fun _ k _ p => h.mem c k p m⟩⟩
  have mem (a b : Deg H) s (m : s ∈ F.sec ↑(b - a)) v (k : v ∈ V a) : R.act a b s *ᵥ v ∈ V b :=
    iff.2 ⟨by rw [mulVec_mulVec, R.one_mul m], fun c p t n => by rw [mulVec_mulVec, R.mul m n]; exact (iff.1 k).2 c p _ (F.mul_mem_sub m n)⟩
  have good := (exactOn_iff (fun _ _ m => (iff.1 m).1) mem).1 fun g c v m z =>
    (h.exact g c v (fun T => (same (ray_convex c _)).le (m T)) z).imp fun _ => .imp_left fun m T => (same (ray_convex c _)).ge (m T)
  refine ⟨GradedComplexes.hilbert ⟨_, GradedComplexes.fin_of_good (g := 0) fun k => ⟨good _ (ray_convex (g := 0) (zero_mem (convex P).Convex) k), (Rk.top_bot_subtype (V _)).trans_ne (Rk.ne_top _ _)⟩⟩,
    fun g c => (GradedComplexes.chi_of_good (good g c)).trans (congrArg ENNReal.toReal ((Rk.top_bot_subtype (V g)).trans (by rw [same c])))⟩

end FormsAsCovers.Summit.Near
