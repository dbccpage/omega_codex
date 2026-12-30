import Gln.GaussianModel.SteinbergRankThree.Line.Sites.Discs

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations GaussianFoundations.Ideles Filter Topology NumberField mixedEmbedding
open Away (adele proj)
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (v : Place K)

def integral : AddSubgroup (Away v) := (Ideles.integral K).toAddSubgroup.comap (adele (v := v) : Away v →+ Adele K)

def square : Set (Away v) := adele ⁻¹' domain K

def realAddr : mixedSpace K →+ Away v :=
  (proj v).toAddMonoidHom.comp (.mk' (withArch · 0) fun _ _ => Adele.ext (by simp) (by simp))

def toGL : Idele K →* (Away v)ˣ := Units.map (proj v).toMonoidHom

variable {v} {w : Place K} {x y : Idele K} {t : (Away v)ˣ} {u : Away v} {z z' : Adele K}

theorem proj_eq_iff : proj v z = proj v z' ↔ arch z = arch z' ∧ ∀ w ≠ v, ev w z = ev w z' :=
  ⟨fun e => ⟨by simpa using congr(Away.inf $e), fun w h => by simpa using congr(Away.fin w h $e)⟩,
    fun e => Away.ext (by simp [e.1]) fun w h => by simp [Away.ev_proj h, e.2 w h]⟩

theorem adele_ext (h : proj v z = proj v z') (k : ev v z = ev v z') : z = z' :=
  Adele.ext (proj_eq_iff.1 h).1 fun w => (eq_or_ne w v).elim (· ▸ k) ((proj_eq_iff.1 h).2 w)

def idele : (Away v)ˣ →* Idele K := Units.map
  { toFun u := adele u + adeleAt v 1
    map_one' := adele_ext (v := v) (by simp) (by simp)
    map_mul' _ _ := adele_ext (v := v) (by simp) (by simp) }

@[simp] theorem coe_toGL (x : Idele K) : (toGL v x).1 = proj v x.1 := rfl
theorem coe_idele (t : (Away v)ˣ) : (idele t).1 = adele t.1 + adeleAt v 1 := rfl
@[fun_prop] theorem continuous_toGL : Continuous (toGL v) := Away.continuous_proj.units_map _
@[fun_prop] theorem continuous_idele : Continuous (idele (v := v)) := Continuous.units_map _ (Away.continuous_adele.add continuous_const)
@[simp] theorem ev_idele (t : (Away v)ˣ) : ev v (idele t).1 = 1 := by simp [coe_idele]
@[simp] theorem proj_idele (t : (Away v)ˣ) : proj v (idele t).1 = t := by simp [coe_idele]
@[simp] theorem arch_idele (t : (Away v)ˣ) : arch (idele t).1 = Away.inf t.1 := by rw [← Away.inf_proj (v := v), proj_idele]
@[simp] theorem toGL_idele (t : (Away v)ˣ) : toGL v (idele t) = t := Units.ext (proj_idele t)
@[simp] theorem toGL_diag (a : Kˣ) : toGL v (diag a) = principal v a := rfl
theorem proj_smul (x : Idele K) (z) : proj v (x.1 * z) = toGL v x • proj v z := map_mul ..
theorem toGL_eq_toGL : toGL v x = toGL v y ↔ arch x.1 = arch y.1 ∧ ∀ w ≠ v, ev w x.1 = ev w y.1 := Units.ext_iff.trans proj_eq_iff
theorem toGL_eq_one : toGL v x = 1 ↔ arch x.1 = 1 ∧ ∀ w ≠ v, ev w x.1 = 1 := by simpa using toGL_eq_toGL (v := v) (x := x) (y := 1)
theorem idele_ext (h : toGL v x = toGL v y) (k : ev v x.1 = ev v y.1) : x = y := Units.ext (adele_ext congr($h.1) k)
@[simp] theorem toGL_π : toGL v (primeIdele v) = 1 := toGL_eq_one.2 ⟨by simp, fun _ => ev_primeIdele_ne⟩
theorem lift_smul (t : (Away v)ˣ) (u) : adele (t • u : Away v) = (idele t).1 * adele u := adele_ext (v := v) (by simp [Units.smul_def]) (by simp)

theorem exists_idele (v : Place K) (c : Class K) : ∃ x : Idele K, ‖ev v x.1‖ = 1 ∧ (x : Class K) = c := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  have z : (uniformiser v : K) ≠ 0 := (v.valuation K).ne_zero_iff.1 (by rw [valuation_uniformiser]; simp)
  refine ⟨x * diag (.mk0 _ z ^ (-ord v x)), ?_, QuotientGroup.mk_mul_of_mem _ ⟨_, rfl⟩⟩
  rw [Units.val_mul, map_mul, norm_mul, map_zpow, ev_zpow, norm_zpow, norm_ev, diag_val, ev_algebraMap, Units.val_mk0, norm_uniformiser, ← mul_zpow,
    mul_inv_cancel₀ (pnorm_pos v).ne', one_zpow]

theorem mem_integral : u ∈ integral v ↔ adele u ∈ Ideles.integral K := .rfl
theorem isOpen_integral : IsOpen (integral v : Set (Away v)) := Ideles.isOpen_integral.preimage Away.continuous_adele

theorem mem_integral_iff : z ∈ Ideles.integral K ↔ ‖ev v z‖ ≤ 1 ∧ proj v z ∈ integral v := by
  refine ⟨fun h => ⟨h v, fun w => ?_⟩, fun h w => ?_⟩ <;> obtain rfl | n := eq_or_ne w v
  exacts [by simp, (congrArg norm (Away.ev_proj n z)).trans_le (h w), h.1, (congrArg norm (Away.ev_proj n z)).ge.trans (h.2 w)]

theorem mul_mem_integral {u' : Away v} (h : u ∈ integral v) (k : u' ∈ integral v) : u * u' ∈ integral v := (Ideles.integral K).mul_mem h k
theorem addr_mem_integral (n : 𝓞 K) : addr v n ∈ integral v := (mem_integral_iff.1 (algebraMap_mem_integral n)).2

theorem isCompact_integral {C : Set (mixedSpace K)} (h : IsCompact C) : IsCompact {u | Away.inf u ∈ C ∧ u ∈ integral v} :=
  Away.isClosedEmbedding_adele.isCompact_preimage (isCompact_cylinder h)

theorem mem_square : u ∈ square v ↔ Away.inf u ∈ ZSpan.fundamentalDomain (latticeBasis K) ∧ u ∈ integral v := .rfl

theorem mem_domain_iff : z ∈ domain K ↔ proj v z ∈ square v ∧ ‖ev v z‖ ≤ 1 := by
  rw [mem_square, Away.inf_proj, and_assoc, and_comm (b := _ ≤ _), ← mem_integral_iff]; rfl

theorem existsUnique_square (u : Away v) : ∃! a, a ∈ disc v 0 ∧ u + addr v a ∈ square v := by
  simpa only [mem_domain_iff (v := v), map_add, Away.proj_adele, Away.proj_algebraMap, Away.ev_adele, zero_add, ev_algebraMap, mem_disc_iff_norm,
    zpow_zero, and_comm] using existsUnique_add_mem_domain (adele u)

theorem adele_realAddr (a) : adele (realAddr v a) = withArch a 0 := adele_ext (Away.proj_adele _) (by simp)
@[simp] theorem inf_realAddr (a) : Away.inf (realAddr v a) = a := by simp [Away.inf_apply, adele_realAddr]
@[simp] theorem ev_lift_realAddr (a) : ev w (adele (realAddr v a)) = 0 := by simp [adele_realAddr]
theorem realAddr_mem (a) : realAddr v a ∈ integral v := mem_integral.2 fun w => by simp
@[fun_prop] theorem continuous_realAddr : Continuous (realAddr v) := Away.continuous_proj.comp (f := (withArch · 0)) (by fun_prop)

theorem mul_realAddr (u : Away v) (a) : u * realAddr v a = realAddr v (Away.inf u * a) := Away.ext (by simp [← Away.inf_apply]) (by simp)

variable (t u) (m : ℤ) (a : K)

@[simp] theorem proj_site : proj v (site (idele t * primeIdele v ^ m) (adele u) a) = u + t • addr v a := by
  rw [site, map_add, proj_smul]; simp

theorem arch_site : arch (site (idele t * primeIdele v ^ m) (adele u) a) = arch (adele (u + t • addr v a)) := by rw [← proj_site t u m, Away.arch_proj]

theorem ev_site (h : w ≠ v) : ev w (site (idele t * primeIdele v ^ m) (adele u) a) = ev w (adele (u + t • addr v a)) := by
  rw [← proj_site t u m, Away.ev_proj h]

theorem norm_site_le : ‖ev v (site (idele t * primeIdele v ^ m) (adele u) a)‖ ≤ 1 ↔ a ∈ disc v m := by
  rw [mem_disc_iff_norm, ← inv_mul_le_one₀ (zpow_pos (pnorm_pos v) m), site, map_add, Away.ev_adele, zero_add, Units.val_mul, map_mul, map_mul, ev_idele,
    one_mul, ev_zpow, norm_mul, norm_zpow, norm_ev_primeIdele, inv_zpow, ev_algebraMap]

theorem site_mem_integral : site (idele t * primeIdele v ^ m) (adele u) a ∈ Ideles.integral K ↔ a ∈ disc v m ∧ u + t • addr v a ∈ integral v := by
  rw [mem_integral_iff (v := v), norm_site_le, proj_site]

end SteinbergRankThree.Line
